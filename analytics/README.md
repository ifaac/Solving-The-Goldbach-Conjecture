# Repository traffic archive

This folder archives **aggregate GitHub repository traffic** for
`ifaac/Solving-The-Goldbach-Conjecture`.

## What is collected

The scheduled workflow calls GitHub's repository Traffic API once per day and
stores:

- daily repository page views and unique-view counts (14-day rolling window);
- daily repository clones and unique-cloner counts (14-day rolling window);
- the ten most popular repository paths (14-day rolling window);
- the ten leading referrers (14-day rolling window).

The workflow keeps one snapshot per UTC date in
[`data/history.jsonl`](data/history.jsonl) and the most recent response in
[`data/latest.json`](data/latest.json). This preserves an archive beyond
GitHub's rolling 14-day API window.

## Required repository secret

Create a fine-grained personal access token with access limited to this
repository and **Administration: read** permission. Add it under:

**Settings → Secrets and variables → Actions → New repository secret**

Use this exact secret name:

`TRAFFIC_TOKEN`

The workflow uses this token only to read the Traffic API. It uses the
workflow's `GITHUB_TOKEN` (with `contents: write`) to commit the snapshots.

## Run it

The workflow runs daily at 02:17 UTC. It can also be started manually from
**Actions → Archive repository traffic → Run workflow** on the `main` branch.

## Important limits

- GitHub returns aggregate counts, not a list of individual visitors.
- "Unique views" and "unique cloners" are counts, not visitor identities.
- This is repository traffic, not a per-page analytics service for a separately
  hosted GitHub Pages site.
- The API exposes only the most recent 14 days at each collection time; this
  workflow archives those rolling responses once per day.
- No IP addresses, cookies, browser fingerprints, or person-level identifiers
  are collected by this workflow.
