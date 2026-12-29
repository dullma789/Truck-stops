#!/usr/bin/env python3
"""
Fetch, merge, and deduplicate North American truck stops and truck parking from:
  1. USDOT / BTS NTAD Truck Stop Parking (ArcGIS FeatureServer - US Public Domain)
  2. OpenStreetMap via Overpass API (US & Canada - ODbL, attribution required)

Outputs:
  - data/truck_stops.csv
  - data/truck_stops.json
  - data/summary.json
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import logging
import math
import re
import time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import requests

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger("truck_stops")

NTAD_QUERY_URL = (
    "https://services.arcgis.com/xOi1kZaI0eWDREZv/arcgis/rest/services/"
    "NTAD_Truck_Stop_Parking/FeatureServer/0/query"
)

OVERPASS_ENDPOINTS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]

USER_AGENT = "TruckStopDatasetBuilder/1.0 (GitHub Actions; +https://openstreetmap.org)"

US_REGIONS = [
    "US-AL", "US-AK", "US-AZ", "US-AR", "US-CA", "US-CO", "US-CT", "US-DE",
    "US-DC", "US-FL", "US-GA", "US-HI", "US-ID", "US-IL", "US-IN", "US-IA",
    "US-KS", "US-KY", "US-LA", "US-ME", "US-MD", "US-MA", "US-MI", "US-MN",
    "US-MS", "US-MO", "US-MT", "US-NE", "US-NV", "US-NH", "US-NJ", "US-NM",
    "US-NY", "US-NC", "US-ND", "US-OH", "US-OK", "US-OR", "US-PA", "US-RI",
    "US-SC", "US-SD", "US-TN", "US-TX", "US-UT", "US-VT", "US-VA", "US-WA",
    "US-WV", "US-WI", "US-WY",
]

CA_REGIONS = [
    "CA-AB", "CA-BC", "CA-MB", "CA-NB", "CA-NL", "CA-NS", "CA-NT",
    "CA-NU", "CA-ON", "CA-PE", "CA-QC", "CA-SK", "CA-YT",
]

ALL_REGIONS = US_REGIONS + CA_REGIONS

# Dedicated heavy-truck brands (catches stops where OSM mappers omitted hgv=yes)
MAJOR_TRUCK_BRANDS_REGEX = (
    "^(Pilot|Flying J|Love'?s|TravelCenters of America|TA Travel Center|"
    "TA Express|Petro Stopping|Petro Travel|Petro-Pass|Sapp Bros|Road Ranger|"
    "AMBEST|ONroute|Irving Big Stop|Big Stop|Bosselman|One9|ONE9|Mr\.? Fuel|"
    "Jubitz|Iowa 80|Little America)"
)

CSV_COLUMNS = [
    "id",
    "name",
    "brand",
    "operator",
    "facility_type",
    "country",
    "state_province",
    "city",
    "county",
    "street_address",
    "postal_code",
    "highway",
    "highway_direction",
    "exit_or_milepost",
    "lat",
    "lon",
    "truck_spaces",
    "truck_spaces_source",
    "paid_parking",
    "showers",
    "toilets",
    "diesel",
    "opening_hours",
    "phone",
    "website",
    "sources",
    "ntad_objectid",
    "osm_ids",
    "merged_count",
]


def clean_str(val: Any) -> str:
    if val is None:
        return ""
    s = str(val).strip()
    if s.lower() in {"null", "none", "n/a", "na", "unknown"}:
        return ""
    return re.sub(r"\s+", " ", s)


def parse_int(val: Any) -> int | None:
    if val is None or isinstance(val, bool):
        return None
    if isinstance(val, (int, float)):
        if math.isnan(val) or val < 0:
            return None
        return int(round(val))
    m = re.search(r"\d+", str(val))
    return int(m.group(0)) if m else None


def normalize_yes_no(val: Any) -> str:
    s = clean_str(val).lower()
    if not s:
        return ""
    if s in {"yes", "true", "1", "designated", "official", "customers"}:
        return "yes"
    if s in {"no", "false", "0"}:
        return "no"
    return s


def normalize_name(name: str) -> str:
    s = clean_str(name).lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    stop_words = {
        "travel", "center", "centre", "stop", "plaza", "station",
        "rest", "area", "truck", "parking", "the", "and", "inc", "llc",
    }
    tokens = [t for t in s.split() if t not in stop_words]
    return " ".join(tokens)


def extract_direction(*texts: str) -> str:
    combined = " ".join(clean_str(t) for t in texts if t)
    if not combined:
        return ""
    patterns = [
        (r"\b(northbound|north\s*bound|nb)\b|\b(?:I|US|SR|HWY|RT|ON|QC|AB|BC|A)[-\s]*\d+\s*N\b", "NB"),
        (r"\b(southbound|south\s*bound|sb)\b|\b(?:I|US|SR|HWY|RT|ON|QC|AB|BC|A)[-\s]*\d+\s*S\b", "SB"),
        (r"\b(eastbound|east\s*bound|eb)\b|\b(?:I|US|SR|HWY|RT|ON|QC|AB|BC|A)[-\s]*\d+\s*E\b", "EB"),
        (r"\b(westbound|west\s*bound|wb)\b|\b(?:I|US|SR|HWY|RT|ON|QC|AB|BC|A)[-\s]*\d+\s*W\b", "WB"),
    ]
    found = set()
    for pat, label in patterns:
        if re.search(pat, combined, flags=re.IGNORECASE):
            found.add(label)
    if len(found) == 1:
        return next(iter(found))
    return ""


def opposite_directions(d1: str, d2: str) -> bool:
    if not d1 or not d2:
        return False
    return {d1, d2} in ({"NB", "SB"}, {"EB", "WB"})


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(min(1.0, math.sqrt(a)))


def fetch_ntad(session: requests.Session, allowed_us_states: set[str] | None = None) -> list[dict[str, Any]]:
    log.info("Fetching USDOT/BTS NTAD Truck Stop Parking...")
    records: list[dict[str, Any]] = []
    offset = 0
    page_size = 1000

    while True:
        params = {
            "where": "1=1",
            "outFields": "*",
            "returnGeometry": "true",
            "outSR": "4326",
            "f": "json",
            "resultOffset": offset,
            "resultRecordCount": page_size,
        }
        resp = session.get(NTAD_QUERY_URL, params=params, timeout=60)
        resp.raise_for_status()
        payload = resp.json()
        if "error" in payload:
            raise RuntimeError(f"NTAD API error: {payload['error']}")

        features = payload.get("features", [])
        if not features:
            break

        for feat in features:
            attrs = feat.get("attributes") or {}
            geom = feat.get("geometry") or {}
            a = {k.lower(): v for k, v in attrs.items()}

            state = clean_str(a.get("state")).upper()
            if allowed_us_states is not None and state not in allowed_us_states:
                continue

            lat = a.get("latitude")
            lon = a.get("longitude")
            if lat is None or lon is None:
                lat = geom.get("y")
                lon = geom.get("x")
            try:
                lat_f = round(float(lat), 6)
                lon_f = round(float(lon), 6)
            except (TypeError, ValueError):
                continue
            if not (-90 <= lat_f <= 90 and -180 <= lon_f <= 180):
                continue

            name = clean_str(a.get("nhs_rest_stop")) or "Unnamed NHS Truck Facility"
            highway = clean_str(a.get("highway_route"))
            mile_post = clean_str(a.get("mile_post"))
            spots = parse_int(a.get("number_of_spots"))
            obj_id = clean_str(a.get("objectid") or a.get("fid"))

            lname = name.lower()
            if any(k in lname for k in ("weigh", "scale", "poe", "port of entry", "inspection")):
                ftype = "weigh_station"
            elif any(k in lname for k in ("welcome", "rest", "service", "plaza", "oasis")):
                ftype = "rest_area"
            else:
                ftype = "truck_parking"

            records.append({
                "name": name,
                "brand": "",
                "operator": "State DOT / Public NHS",
                "facility_type": ftype,
                "country": "US",
                "state_province": state,
                "city": clean_str(a.get("municipality")),
                "county": clean_str(a.get("county")),
                "street_address": "",
                "postal_code": "",
                "highway": highway,
                "highway_direction": extract_direction(name, highway),
                "exit_or_milepost": f"MP {mile_post}" if mile_post else "",
                "lat": lat_f,
                "lon": lon_f,
                "truck_spaces": spots,
                "truck_spaces_source": "ntad" if spots is not None else "",
                "paid_parking": "no",
                "showers": "",
                "toilets": "",
                "diesel": "",
                "opening_hours": "",
                "phone": "",
                "website": "",
                "sources": ["ntad"],
                "ntad_objectid": obj_id,
                "osm_ids": [],
                "merged_count": 1,
            })

        log.info("  NTAD fetched %d features (offset %d)", len(features), offset)
        if not payload.get("exceededTransferLimit") and len(features) < page_size:
            break
        offset += len(features)

    log.info("NTAD total kept: %d records", len(records))
    return records


def build_overpass_query(iso_region: str) -> str:
    return f"""
[out:json][timeout:120];
area["ISO3166-2"="{iso_region}"]->.searchArea;
(
  nwr["amenity"="fuel"]["hgv"~"^(yes|designated|official)$"](area.searchArea);
  nwr["amenity"="fuel"]["truck"~"^(yes|designated|official)$"](area.searchArea);
  nwr["amenity"="fuel"]["brand"~"{MAJOR_TRUCK_BRANDS_REGEX}",i](area.searchArea);
  nwr["highway"="services"]["hgv"!="no"](area.searchArea);
  nwr["highway"="rest_area"]["hgv"~"^(yes|designated|official)$"](area.searchArea);
  nwr["amenity"="parking"]["hgv"~"^(yes|designated|official)$"]["access"!~"^(private|no|customers|delivery|permit)$"](area.searchArea);
  nwr["amenity"="parking"]["parking"="truck"]["access"!~"^(private|no|customers|delivery|permit)$"](area.searchArea);
);
out center tags;
""".strip()


def query_overpass_region(
    session: requests.Session,
    iso_region: str,
    max_retries: int = 4,
) -> list[dict[str, Any]]:
    query = build_overpass_query(iso_region)
    last_err: Exception | None = None

    for attempt in range(max_retries):
        endpoint = OVERPASS_ENDPOINTS[attempt % len(OVERPASS_ENDPOINTS)]
        try:
            resp = session.post(
                endpoint,
                data={"data": query},
                headers={"User-Agent": USER_AGENT},
                timeout=150,
            )
            if resp.status_code in (429, 502, 503, 504):
                wait = min(60, 5 * (2 ** attempt))
                log.warning(
                    "  %s got HTTP %s from %s; retrying in %ss",
                    iso_region, resp.status_code, endpoint, wait,
                )
                time.sleep(wait)
                continue
            resp.raise_for_status()
            data = resp.json()
            return data.get("elements", [])
        except (requests.RequestException, ValueError) as exc:
            last_err = exc
            wait = min(60, 5 * (2 ** attempt))
            log.warning("  %s error via %s (%s); retrying in %ss", iso_region, endpoint, exc, wait)
            time.sleep(wait)

    log.error("Failed to fetch OSM region %s after %d attempts: %s", iso_region, max_retries, last_err)
    return []


def osm_element_to_record(el: dict[str, Any], country: str, state_prov: str) -> dict[str, Any] | None:
    tags = el.get("tags") or {}
    osm_type = el.get("type", "node")
    osm_id = el.get("id")
    if osm_id is None:
        return None

    lat = el.get("lat")
    lon = el.get("lon")
    if lat is None or lon is None:
        center = el.get("center") or {}
        lat = center.get("lat")
        lon = center.get("lon")
    try:
        lat_f = round(float(lat), 6)
        lon_f = round(float(lon), 6)
    except (TypeError, ValueError):
        return None

    amenity = clean_str(tags.get("amenity")).lower()
    highway_tag = clean_str(tags.get("highway")).lower()

    if amenity == "fuel":
        ftype = "truck_stop"
    elif highway_tag == "services":
        ftype = "service_plaza"
    elif highway_tag == "rest_area":
        ftype = "rest_area"
    else:
        ftype = "truck_parking"

    name = clean_str(tags.get("name") or tags.get("brand") or tags.get("operator"))
    brand = clean_str(tags.get("brand"))
    operator = clean_str(tags.get("operator"))
    if not name:
        fallback_map = {
            "truck_stop": "Unnamed Truck Stop",
            "service_plaza": "Unnamed Highway Service Plaza",
            "rest_area": "Unnamed Rest Area",
            "truck_parking": "Unnamed Truck Parking",
        }
        name = fallback_map[ftype]

    house = clean_str(tags.get("addr:housenumber"))
    street = clean_str(tags.get("addr:street"))
    street_address = f"{house} {street}".strip() if (house or street) else clean_str(tags.get("addr:full"))

    spaces = parse_int(tags.get("capacity:hgv") or tags.get("hgv:capacity"))
    if spaces is None and ftype == "truck_parking" and clean_str(tags.get("parking")).lower() == "truck":
        spaces = parse_int(tags.get("capacity"))

    fee_raw = clean_str(tags.get("fee") or tags.get("fee:hgv"))
    paid_parking = normalize_yes_no(fee_raw)
    if paid_parking == "" and clean_str(tags.get("charge")):
        paid_parking = "yes"

    diesel = normalize_yes_no(tags.get("fuel:hgv_diesel") or tags.get("fuel:diesel"))
    if diesel == "" and amenity == "fuel":
        diesel = "yes"

    highway_ref = clean_str(tags.get("ref") or tags.get("highway:ref") or tags.get("addr:highway"))
    exit_ref = clean_str(tags.get("exit") or tags.get("junction:ref"))

    return {
        "name": name,
        "brand": brand,
        "operator": operator,
        "facility_type": ftype,
        "country": country,
        "state_province": state_prov,
        "city": clean_str(tags.get("addr:city") or tags.get("addr:town") or tags.get("addr:village")),
        "county": clean_str(tags.get("addr:county")),
        "street_address": street_address,
        "postal_code": clean_str(tags.get("addr:postcode")),
        "highway": highway_ref,
        "highway_direction": extract_direction(name, highway_ref, clean_str(tags.get("direction"))),
        "exit_or_milepost": f"Exit {exit_ref}" if exit_ref else "",
        "lat": lat_f,
        "lon": lon_f,
        "truck_spaces": spaces,
        "truck_spaces_source": "osm" if spaces is not None else "",
        "paid_parking": paid_parking,
        "showers": normalize_yes_no(tags.get("shower") or tags.get("showers")),
        "toilets": normalize_yes_no(tags.get("toilets")),
        "diesel": diesel,
        "opening_hours": clean_str(tags.get("opening_hours")),
        "phone": clean_str(tags.get("phone") or tags.get("contact:phone")),
        "website": clean_str(tags.get("website") or tags.get("contact:website")),
        "sources": ["osm"],
        "ntad_objectid": "",
        "osm_ids": [f"{osm_type}/{osm_id}"],
        "merged_count": 1,
    }


def fetch_osm(session: requests.Session, regions: list[str], sleep_sec: float = 2.0) -> list[dict[str, Any]]:
    log.info("Fetching OpenStreetMap truck stops across %d regions...", len(regions))
    seen_osm_ids: set[str] = set()
    records: list[dict[str, Any]] = []

    for idx, iso_region in enumerate(regions, start=1):
        country, state_prov = iso_region.split("-", 1)
        elements = query_overpass_region(session, iso_region)
        added = 0
        for el in elements:
            rec = osm_element_to_record(el, country, state_prov)
            if not rec:
                continue
            oid = rec["osm_ids"][0]
            if oid in seen_osm_ids:
                continue
            seen_osm_ids.add(oid)
            records.append(rec)
            added += 1

        log.info("  [%d/%d] %s -> %d new OSM records", idx, len(regions), iso_region, added)
        if idx < len(regions) and sleep_sec > 0:
            time.sleep(sleep_sec)

    log.info("OSM total unique elements: %d records", len(records))
    return records


def record_priority(rec: dict[str, Any]) -> tuple[int, int, int]:
    type_rank = {
        "truck_stop": 4,
        "service_plaza": 3,
        "rest_area": 2,
        "weigh_station": 2,
        "truck_parking": 1,
    }.get(rec["facility_type"], 0)
    is_named = 0 if rec["name"].startswith("Unnamed ") else 1
    filled_fields = sum(
        1 for k in (
            "brand", "street_address", "city", "highway", "truck_spaces",
            "showers", "toilets", "phone", "website", "opening_hours",
        )
        if rec.get(k) not in ("", None)
    )
    return (type_rank, is_named, filled_fields)


def names_compatible(r1: dict[str, Any], r2: dict[str, Any]) -> bool:
    if r1["name"].startswith("Unnamed ") or r2["name"].startswith("Unnamed "):
        return True
    b1 = normalize_name(r1.get("brand", ""))
    b2 = normalize_name(r2.get("brand", ""))
    if b1 and b2:
        if b1 == b2 or b1 in b2 or b2 in b1:
            return True
        return False

    n1 = normalize_name(r1["name"])
    n2 = normalize_name(r2["name"])
    if not n1 or not n2:
        return True
    if n1 == n2 or n1 in n2 or n2 in n1:
        return True

    t1, t2 = set(n1.split()), set(n2.split())
    overlap = len(t1 & t2) / max(1, min(len(t1), len(t2)))
    return overlap >= 0.5


def can_merge(
    r1: dict[str, Any],
    r2: dict[str, Any],
    dist_m: float,
    osm_radius_m: float,
    ntad_radius_m: float,
) -> bool:
    if r1["country"] != r2["country"]:
        return False
    if opposite_directions(r1["highway_direction"], r2["highway_direction"]):
        return False

    has_ntad = ("ntad" in r1["sources"]) or ("ntad" in r2["sources"])
    has_osm = ("osm" in r1["sources"]) or ("osm" in r2["sources"])

    if has_ntad and has_osm and r1["sources"] != r2["sources"]:
        if dist_m > ntad_radius_m:
            return False
        types = {r1["facility_type"], r2["facility_type"]}
        if "truck_stop" in types and (r1["brand"] or r2["brand"]):
            return False
        return True

    if dist_m > osm_radius_m:
        return False

    types = {r1["facility_type"], r2["facility_type"]}
    if "truck_parking" in types and len(types) == 2:
        return names_compatible(r1, r2)

    if r1["facility_type"] == r2["facility_type"]:
        return names_compatible(r1, r2)

    return False


def merge_two_records(a: dict[str, Any], b: dict[str, Any]) -> dict[str, Any]:
    primary, secondary = (a, b) if record_priority(a) >= record_priority(b) else (b, a)
    merged = dict(primary)

    if merged["name"].startswith("Unnamed ") and not secondary["name"].startswith("Unnamed "):
        merged["name"] = secondary["name"]

    scalar_fields = [
        "brand", "operator", "state_province", "city", "county",
        "street_address", "postal_code", "highway", "highway_direction",
        "exit_or_milepost", "paid_parking", "showers", "toilets", "diesel",
        "opening_hours", "phone", "website", "ntad_objectid",
    ]
    for field in scalar_fields:
        if not merged.get(field) and secondary.get(field):
            merged[field] = secondary[field]

    s1, s2 = merged.get("truck_spaces"), secondary.get("truck_spaces")
    if s1 is None and s2 is not None:
        merged["truck_spaces"] = s2
        merged["truck_spaces_source"] = secondary.get("truck_spaces_source", "")
    elif s1 is not None and s2 is not None:
        if secondary.get("truck_spaces_source") == "ntad" and merged.get("truck_spaces_source") != "ntad":
            merged["truck_spaces"] = s2
            merged["truck_spaces_source"] = "ntad"
        elif s2 > s1 and merged.get("truck_spaces_source") == secondary.get("truck_spaces_source"):
            merged["truck_spaces"] = s2

    merged["sources"] = sorted(set(primary["sources"]) | set(secondary["sources"]))
    merged["osm_ids"] = sorted(set(primary["osm_ids"]) | set(secondary["osm_ids"]))
    merged["merged_count"] = primary["merged_count"] + secondary["merged_count"]
    return merged


def deduplicate_records(
    records: list[dict[str, Any]],
    osm_radius_m: float = 150.0,
    ntad_radius_m: float = 300.0,
) -> list[dict[str, Any]]:
    log.info(
        "Deduplicating %d raw records (OSM radius=%sm, NTAD radius=%sm)...",
        len(records), osm_radius_m, ntad_radius_m,
    )
    ordered = sorted(records, key=record_priority, reverse=True)

    cell_deg = 0.005
    grid: dict[tuple[int, int], list[int]] = defaultdict(list)
    clusters: list[dict[str, Any]] = []

    for rec in ordered:
        cx = int(math.floor(rec["lat"] / cell_deg))
        cy = int(math.floor(rec["lon"] / cell_deg))

        best_idx: int | None = None
        best_dist = float("inf")

        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for c_idx in grid.get((cx + dx, cy + dy), ()):
                    cand = clusters[c_idx]
                    d = haversine_m(rec["lat"], rec["lon"], cand["lat"], cand["lon"])
                    if d < best_dist and can_merge(rec, cand, d, osm_radius_m, ntad_radius_m):
                        best_dist = d
                        best_idx = c_idx

        if best_idx is not None:
            clusters[best_idx] = merge_two_records(clusters[best_idx], rec)
        else:
            new_idx = len(clusters)
            clusters.append(rec)
            grid[(cx, cy)].append(new_idx)

    for rec in clusters:
        key_parts = [
            rec["country"],
            rec["state_province"],
            rec["ntad_objectid"] or (rec["osm_ids"][0] if rec["osm_ids"] else ""),
            f"{rec['lat']:.4f}",
            f"{rec['lon']:.4f}",
        ]
        digest = hashlib.sha1("|".join(key_parts).encode("utf-8")).hexdigest()[:12]
        rec["id"] = f"ts_{digest}"

    clusters.sort(key=lambda r: (r["country"], r["state_province"], r["name"].lower(), r["id"]))
    log.info(
        "Deduplication complete: %d raw -> %d clean stops (%d merged)",
        len(records), len(clusters), len(records) - len(clusters),
    )
    return clusters


def write_outputs(stops: list[dict[str, Any]], out_dir: Path, raw_counts: dict[str, int]) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    generated_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    csv_path = out_dir / "truck_stops.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_COLUMNS)
        writer.writeheader()
        for stop in stops:
            row = dict(stop)
            row["sources"] = ";".join(stop["sources"])
            row["osm_ids"] = ";".join(stop["osm_ids"])
            row["truck_spaces"] = "" if stop["truck_spaces"] is None else stop["truck_spaces"]
            writer.writerow({k: row.get(k, "") for k in CSV_COLUMNS})

    by_country = Counter(s["country"] for s in stops)
    by_type = Counter(s["facility_type"] for s in stops)
    by_source = Counter("+".join(s["sources"]) for s in stops)
    by_region = Counter(f"{s['country']}-{s['state_province']}" for s in stops)

    metadata = {
        "generated_at_utc": generated_at,
        "total_stops": len(stops),
        "raw_counts": raw_counts,
        "by_country": dict(sorted(by_country.items())),
        "by_facility_type": dict(sorted(by_type.items())),
        "by_source": dict(sorted(by_source.items())),
        "attribution": {
            "usdot_ntad": "USDOT Bureau of Transportation Statistics / FHWA NTAD Truck Stop Parking (U.S. Public Domain, 17 U.S.C. 101).",
            "openstreetmap": "Map data (c) OpenStreetMap contributors, available under the Open Database License (ODbL).",
        },
    }

    json_path = out_dir / "truck_stops.json"
    with json_path.open("w", encoding="utf-8") as f:
        json.dump({"metadata": metadata, "stops": stops}, f, indent=2, ensure_ascii=False)

    summary = {**metadata, "by_region": dict(sorted(by_region.items()))}
    summary_path = out_dir / "summary.json"
    with summary_path.open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)

    log.info("Wrote %s, %s, and %s", csv_path, json_path, summary_path)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Fetch and merge US/Canada truck stop data.")
    parser.add_argument(
        "--regions",
        default="",
        help="Optional comma-separated ISO3166-2 regions (e.g. CA-ON,US-MI). Blank = all US & Canada.",
    )
    parser.add_argument("--out-dir", default="data", help="Output directory (default: data)")
    parser.add_argument("--osm-radius-m", type=float, default=150.0, help="OSM merge radius in meters")
    parser.add_argument("--ntad-radius-m", type=float, default=300.0, help="NTAD+OSM merge radius in meters")
    parser.add_argument("--sleep", type=float, default=2.0, help="Seconds between Overpass requests")
    parser.add_argument("--skip-ntad", action="store_true", help="Skip USDOT NTAD fetch")
    parser.add_argument("--skip-osm", action="store_true", help="Skip OpenStreetMap fetch")
    args = parser.parse_args()

    if args.regions.strip():
        regions = [r.strip().upper() for r in args.regions.split(",") if r.strip()]
        invalid = [r for r in regions if r not in ALL_REGIONS]
        if invalid:
            raise SystemExit(f"Unknown region codes: {', '.join(invalid)}")
        allowed_us_states = {r.split("-")[1] for r in regions if r.startswith("US-")}
    else:
        regions = ALL_REGIONS
        allowed_us_states = None

    session = requests.Session()
    ntad_records: list[dict[str, Any]] = []
    osm_records: list[dict[str, Any]] = []

    if not args.skip_ntad and (allowed_us_states is None or len(allowed_us_states) > 0):
        ntad_records = fetch_ntad(session, allowed_us_states=allowed_us_states)

    if not args.skip_osm:
        osm_records = fetch_osm(session, regions=regions, sleep_sec=args.sleep)

    combined = ntad_records + osm_records
    deduped = deduplicate_records(
        combined,
        osm_radius_m=args.osm_radius_m,
        ntad_radius_m=args.ntad_radius_m,
    )

    write_outputs(
        deduped,
        out_dir=Path(args.out_dir),
        raw_counts={"ntad": len(ntad_records), "osm": len(osm_records)},
    )


if __name__ == "__main__":
    main()
