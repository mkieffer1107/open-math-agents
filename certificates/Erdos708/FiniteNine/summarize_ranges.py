"""Combine disjoint maximum tables and explicit new proof rows."""
import argparse
import csv
import gzip
from pathlib import Path


def read_table(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            yield int(row["maximum"]), row


def baseline(path, first, last):
    rows = {}
    for m, row in read_table(path):
        if m in rows or row["status"] not in {"proved", "open"}:
            raise ValueError(f"Invalid or duplicate baseline row {m}")
        rows[m] = row["status"] == "proved"
    if set(rows) != set(range(first, last + 1)):
        raise ValueError(f"Incomplete baseline {first} through {last}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--additional", type=Path, action="append", default=[],
                        help="TSV of additional proof rows; a status column may mark open rows")
    parser.add_argument("--write-remaining", type=Path)
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    records = baseline(source / "middle-maxima.tsv.gz", 141, 13309)
    records.update(baseline(source / "upper-maxima.tsv.gz", 13310, 29999))
    for path in args.additional:
        seen = set()
        added = 0
        for m, row in read_table(path):
            status = row.get("status", "proved")
            if m not in records or m in seen or status not in {"proved", "open"}:
                raise ValueError(f"Invalid supplementary row {m}")
            if status == "proved" and int(row.get("after_grouped_prime_check", 0)) != 0:
                raise ValueError(f"Unresolved grouped-prime targets at {m}")
            seen.add(m)
            if status == "proved" and not records[m]:
                records[m] = True
                added += 1
        print(f"{path.name}: {added} additional maxima")
    missing = sorted(m for m, proved in records.items() if not proved)
    for lo, hi in ((141, 351), (352, 13309), (13310, 29999), (141, 29999)):
        certified = sum(records[m] for m in range(lo, hi + 1))
        print(f"{lo} through {hi}: {certified} certified, {hi-lo+1-certified} open")
    print("Smallest and largest unresolved maximum:", (missing[0], missing[-1]) if missing else "none")
    if args.write_remaining:
        args.write_remaining.write_text("".join(f"{m}\n" for m in missing), encoding="ascii")


if __name__ == "__main__":
    main()
