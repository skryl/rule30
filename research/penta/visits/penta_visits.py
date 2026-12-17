"""Physical checks of Penta's moving two-tap observer on small raw rows.

Penta.Observer.marker gives the 9-bit row 10 ++ singleton ++ 01 on
blank tails. The binary table is available to the external reader.
The native runner knows only the initial rows, never the table.
"""

from research import REPO_ROOT
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program
from research.track.origin.track_origin import initial

ROOT = REPO_ROOT
PERIOD = 2048


def encode(digits):
    if any(r not in "01234" for r in digits):
        raise ValueError("expected a string of digits 0..4")
    return "".join("0"*int(r)+"1"+"0"*(4-int(r)) for r in digits)


def table(payload):
    return Program(("10000", "10", "10000", "0", encode(payload)))


def literal(payload, digits):
    """The full header used by Observer.fixed. No advances or simulated queries."""
    return initial(table(payload), encode(digits))


def compile_runner(path):
    subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-O3", "-Wall", "-Wextra",
                    str(ROOT / "native/penta_taps.cpp"), "-o", str(path)], check=True)


class Taps(NamedTuple):
    head_distance: int
    head: int
    empty_distance: int
    empty: int


def gather(path, last, backend="auto"):
    if last not in range(7):
        raise ValueError("last command must be 0..6")
    lines = subprocess.check_output([str(path), str(last), backend], text=True).splitlines()
    samples = {}
    for line in lines[1:]:
        r, n, *fields = map(int, line.split())
        samples[r, n] = Taps(*fields)
    if set(samples) != {(r, n) for r in range(5) for n in range(last+1)}:
        raise AssertionError("incomplete sample table")
    return lines[0], samples


class Visit(NamedTuple):
    command: int
    head_date: int
    head_site: int
    high: bool
    date: int
    site: int
    empty: bool


def observe(samples, payload, digit, last=6):
    """Compute positions only from earlier Rule 30 reads and the fixed program.

    At ray j+2 the physical period in panel units divides 8*2**j.
    The native runner tabulates residues 0, 2, 4, 6 in units of 2**j
    at both taps. The residue 2 also supplies Retry.reference.
    """
    if digit not in range(5) or last not in range(7):
        raise ValueError("expected digit 0..4 and last command 0..6")
    program = table(payload)
    elapsed = 1+body(encode(str(digit)))
    extent = 15
    for n in range(last+1):
        z = samples[digit, n]
        j = 3*n
        unit = 1 << j
        if elapsed % (2*unit) != unit:
            raise AssertionError("visit is not aligned")
        d = unit if z.empty & 2 else 3*unit
        high = bool(z.head & (1 << (((elapsed+3*unit) >> (j+1)) % 4)))
        empty = bool(z.empty & (1 << (((elapsed+d) >> (j+1)) % 4)))
        t = PERIOD*(elapsed+d)+1
        u = PERIOD*(elapsed+3*unit)+1
        yield Visit(n, u, u-z.head_distance, high, t, t-z.empty_distance, empty)
        if empty:
            elapsed += 7*unit
            extent += 3
        else:
            added = program.rules[n % 5] if high else ""
            elapsed += unit*(1 if high else 3)+(body(added) << extent)
            extent += 3*len(added)


def replay(samples, payload, digit, last=6):
    """Check the observed trace against a separate binary CTS interpreter."""
    visits = list(observe(samples, payload, digit, last))
    states = list(table(payload).states(encode(str(digit)), last))
    for v in visits:
        tape = states[v.command][1] if v.command < len(states) else ""
        if (v.high, v.empty) != (tape.startswith("1"), not tape):
            raise AssertionError((digit, v, tape))
        if v.date > v.head_date or (v.command and visits[v.command-1].head_date >= v.date):
            raise AssertionError(("chronology", v))
    return visits


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--last", type=int, choices=range(7), default=6)
    ap.add_argument("--payload", default="3")
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "penta_taps"
        compile_runner(path)
        backend, samples = gather(path, args.last, args.backend)
    print(backend, table(args.payload).rules)
    for digit in range(5):
        visits = replay(samples, args.payload, digit, args.last)
        trace = "".join("-" if t.empty else str(int(t.high)) for t in visits)
        print("10"+encode(str(digit))+"01", trace, visits[-1])


if __name__ == "__main__":
    main()
