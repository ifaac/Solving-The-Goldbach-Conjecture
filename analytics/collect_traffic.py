#!/usr/bin/env python3
"""Archive aggregate GitHub repository traffic metrics.

This uses GitHub's repository Traffic API. It does not collect visitor IP
addresses, cookies, browser fingerprints, or person-level identities.
"""
from __future__ import annotations

import json
import os
import sys
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent
DATA_DIR = ROOT / "data"
LATEST_PATH = DATA_DIR / "latest.json"
HISTORY_PATH = DATA_DIR / "history.jsonl"
API_VERSION = "2022-11-28"


def get_json(url: str, token: str):
    request = Request(
        url,
        headers={
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {token}",
            "X-GitHub-Api-Version": API_VERSION,
            "User-Agent": "goldbach-traffic-archive",
        },
        method="GET",
    )
    try:
        with urlopen(request, timeout=30) as response:
            return json.loads(response.read().decode("utf-8"))
    except HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")
        if exc.code in (401, 403):
            raise RuntimeError(
                "GitHub denied access to the Traffic API. Set the repository "
                "secret TRAFFIC_TOKEN to a fine-grained personal access token "
                "with access to this repository and Administration: read. "
                f"GitHub response: HTTP {exc.code}: {body}"
            ) from exc
        raise RuntimeError(f"GitHub API returned HTTP {exc.code}: {body}") from exc
    except URLError as exc:
        raise RuntimeError(f"Could not reach GitHub API: {exc}") from exc


def write_json(path: Path, value) -> None:
    path.write_text(
        json.dumps(value, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


def archive_snapshot(snapshot: dict) -> None:
    """Keep one snapshot per UTC date; reruns replace that date's entry."""
    date_key = snapshot["collected_at"][:10]
    previous: dict[str, dict] = {}

    if HISTORY_PATH.exists():
        for line_number, line in enumerate(
            HISTORY_PATH.read_text(encoding="utf-8").splitlines(), start=1
        ):
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
            except json.JSONDecodeError as exc:
                raise RuntimeError(
                    f"Malformed JSON in {HISTORY_PATH} at line {line_number}"
                ) from exc
            key = entry.get("collected_at", "")[:10]
            if key:
                previous[key] = entry

    previous[date_key] = snapshot
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    with HISTORY_PATH.open("w", encoding="utf-8", newline="\n") as stream:
        for key in sorted(previous):
            stream.write(json.dumps(previous[key], ensure_ascii=False) + "\n")


def main() -> int:
    repository = os.environ.get("GITHUB_REPOSITORY", "").strip()
    token = os.environ.get("TRAFFIC_TOKEN", "").strip()

    if not repository or "/" not in repository:
        print("GITHUB_REPOSITORY must be set as owner/repository.", file=sys.stderr)
        return 2
    if not token:
        print(
            "Missing TRAFFIC_TOKEN. Add a repository Actions secret containing "
            "a fine-grained token with Administration: read.",
            file=sys.stderr,
        )
        return 2

    base = f"https://api.github.com/repos/{repository}"
    endpoints = {
        "views": f"{base}/traffic/views?per=day",
        "clones": f"{base}/traffic/clones?per=day",
        "popular_paths": f"{base}/traffic/popular/paths",
        "popular_referrers": f"{base}/traffic/popular/referrers",
    }

    snapshot = {
        "schema_version": 1,
        "repository": repository,
        "collected_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "window_days": 14,
        "data_source": "GitHub repository Traffic API",
    }

    for name, url in endpoints.items():
        print(f"Fetching {name}...")
        snapshot[name] = get_json(url, token)

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    write_json(LATEST_PATH, snapshot)
    archive_snapshot(snapshot)

    views = snapshot["views"]
    clones = snapshot["clones"]
    print(
        "Archived aggregate traffic for "
        f"{repository}: views={views.get('count', 0)}, "
        f"unique_views={views.get('uniques', 0)}, "
        f"clones={clones.get('count', 0)}, "
        f"unique_cloners={clones.get('uniques', 0)}."
    )
    print(f"Latest snapshot: {LATEST_PATH}")
    print(f"History archive: {HISTORY_PATH}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as error:
        print(f"ERROR: {error}", file=sys.stderr)
        raise SystemExit(1)
