"""Reproduce bounded enumeration and compare the three native kernels."""
from research import REPO_ROOT
import argparse
import json
from pathlib import Path
import statistics
import subprocess

from research.general.rule30.rule30 import Program
from research.general.search.search import Code, counterexample, synthesize


ROOT = REPO_ROOT
BASE = dict(rules="11,", bound=2, steps=2, width=6, period=6, stride=10, detector=4)


def native(backend="auto", threads=1, **params):
    cmd = [str(ROOT / "fast"), "--backend", backend, "--threads", str(threads)]
    for key, value in params.items():
        cmd.extend(["--" + key, str(value)])
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    return json.loads(proc.stdout)


def benchmark():
    report = []
    reference = None
    for backend, threads in [("scalar", 1), ("avx2", 1), ("avx512", 1), ("auto", 4)]:
        times = []
        for _ in range(5):
            try:
                result = native(backend, threads, **BASE)
            except RuntimeError as exc:
                if "unsupported backend" in str(exc):
                    break
                raise
            times.append(result.pop("seconds"))
            actual = result.pop("backend")
            if reference is None:
                reference = result
            if reference != result:
                raise RuntimeError("different exhaustive results")
        if times:
            report.append(dict(backend=actual, threads=threads, seconds=times,
                               median=statistics.median(times)))
    return dict(parameters=BASE, enumeration=reference, timings=report)


def check(params, threads):
    result = native(threads=threads, **params)
    if result["code"]:
        program = Program(tuple(params["rules"].split(",")))
        code = Code(**result["code"])
        b, n, k = (params[key] for key in ("bound", "steps", "stride"))
        failure = counterexample(program, code, b, n, k)
        if failure:
            raise RuntimeError(f"native candidate failed replay: {failure}")
        result["extended_failure"] = counterexample(program, code, b+1, n+1, k)
    return {**params, **result}


def sweep(threads):
    # Requiring one more clock can only remove matches, so extend survivors.
    for width in range(2, 9):
        for stride in range(1, 13):
            params = dict(BASE, width=width, stride=stride)
            result = check(params, threads)
            yield result
            if result["matches"]:
                yield check(dict(params, steps=3), threads)


def refine(rows, threads):
    for record in rows:
        if record["steps"] == 3 and record["matches"]:
            params = {key: record[key] for key in BASE}
            yield check(dict(params, bound=3, steps=4), threads)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["sweep", "bench", "smt", "refine"])
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if args.mode == "sweep":
        for record in sweep(args.threads):
            print(json.dumps(record), flush=True)
    elif args.mode == "refine":
        with (ROOT / "results" / "sweep.jsonl").open() as saved:
            for record in refine(map(json.loads, saved), args.threads):
                print(json.dumps(record), flush=True)
    elif args.mode == "bench":
        print(json.dumps(benchmark(), indent=2))
    else:
        params = BASE.copy()
        program = Program(tuple(params.pop("rules").split(",")))
        print(json.dumps(dict(parameters=BASE, **synthesize(program, **params, timeout=30000)), indent=2))
