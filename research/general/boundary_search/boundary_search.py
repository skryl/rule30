"""Exact exterior classes for the pilot's six shortest nonempty inputs."""
import argparse
import json
import os
import subprocess

from research.general.pass_search.pass_search import ROOT, Layout, conflict, trials


ARCHIVE = ROOT / "results" / "boundary.jsonl"
AUDIT = ((3, 8, "lookup"), (4, 10, "exact"))


def search(width, tau, mode, threads=1, first=False):
    args = [str(ROOT / "exterior"), str(width), str(tau), mode, str(threads)]
    if first:
        args.append("--first")
    row = json.loads(subprocess.check_output(args, text=True))
    del row["seconds"]
    if row["status"] == "sat":
        layout = Layout(**row["layout"])
        for bound, passes in [(2, 1), (3, 1), (2, 2)]:
            cases = trials(width, tau, bound, passes)
            error = conflict(layout, cases, exact=mode == "exact")
            if (bound, passes) == (2, 1):
                if error:
                    raise RuntimeError(f"invalid exterior witness: {error}")
            else:
                row[f"failure_{bound}_{passes}"] = error
    return row


def sweep(threads):
    for width in range(2, 5):
        for tau in range(2*width, 2*width+3):
            # With four distinct labels on four blocks both semantics agree.
            for mode in (["lookup"] if width == 2 else ["exact", "lookup"]):
                yield search(width, tau, mode, threads, first=width == 4 and mode == "lookup")


def replay(threads):
    records = [json.loads(line) for line in ARCHIVE.read_text().splitlines()]
    for width, tau, mode in AUDIT:
        row, = [v for v in records if (v["width"], v["tau"], v["mode"]) == (width, tau, mode)]
        args = [str(ROOT / "exterior_replay"), str(width), str(tau), mode]
        stats = json.loads(subprocess.check_output(args, text=True,
                                                    env=dict(os.environ, OMP_NUM_THREADS=str(threads))))
        keys = ("classes", "one_bit_matches", "one_bit_classes", "extensions", "matches")
        if stats != {k: row[k] for k in keys}:
            raise RuntimeError(f"physical cone replay disagrees with {row}: {stats}")
        yield dict(width=width, tau=tau, mode=mode, **stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--replay", action="store_true",
                        help="compare the two largest exclusions to the AVX-512 cone search")
    args = parser.parse_args()
    if args.threads <= 0:
        parser.error("expected positive thread count")
    for row in (replay if args.replay else sweep)(args.threads):
        print(json.dumps(row, separators=(",", ":")), flush=True)
