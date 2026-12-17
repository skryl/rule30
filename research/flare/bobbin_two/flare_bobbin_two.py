"""Classify all 155 Bobbin FIFOs with zero, one or two entries.

The physical installer uses just the next write position and one pin
for each present residue. The separate verifier checks source behavior.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end, natural
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import SHIELD, UPPER
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SUPPORT = (
    (1 << 84) | 0x107AD99E78, 0x98C80026FAD99E78,
    (1 << 86) | 0x107AD99E78, (1 << 87) | 0x873AD99E78, (1 << 88) | 0x107AD99E78,
)
POINTER = (84, 63, 86, 87, 88)
FIRST = (
    (48, 44, 49, 39, 38), (39, 40, 48, 38, 36), (50, 40, 37, 42, 43),
    (41, 38, 43, 45, 44), (48, 40, 41, 37, 43),
)
SECOND = (
    (40, 41, 43, 37, 42), (43, 47, 50, 44, 35), (51, 44, 45, 48, 41),
    (42, 36, 31, 48, 40), (44, 50, 51, 45, 49),
)


def inputs():
    for q in range(5):
        for size in range(3):
            for w in product(range(5), repeat=size):
                yield State(q, w)


def stock(s):
    if s.write not in range(5) or len(s.ones) > 2 or any(r not in range(5) for r in s.ones):
        raise ValueError("expected at most two residues modulo five")
    z = SUPPORT[s.write]
    for bank, r in zip((FIRST, SECOND), s.ones):
        z |= 1 << bank[s.write][r]
    return z


def install(n, tape):
    """No source execution and no search for a verdict."""
    z = stock(scan(0, tape))
    return Row(f"{z:b}"[::-1], 9+13*natural(n), LEFT)


def verify_source(s):
    """Independent source certificate using a closed region or a repeated FIFO."""
    seen = set()
    for turns in range(22):
        if not s.ones:
            return turns, "empty"
        if s in seen:
            return turns, "cycle"
        if s.write == 4 and 3 not in s.ones:
            return turns, "closed"
        seen.add(s)
        s = send(*s)
    raise AssertionError("missing certificate")


@dataclass(frozen=True)
class Reading:
    state: State
    source: str
    sweeps: int
    upper: int | None
    lower: int | None
    first_00_end: int | None
    through: int
    backend: str


def replay(n, tape, *, backend="auto"):
    x = install(n, tape)
    a, end = x.start, 1349+26*n
    probes = [(t, j, w) for t in range(end+1) for j, w in ((-2, 5), (a-6, 38))]
    name, obs = sample(x, probes, backend)
    seen = obs[::2]
    rows = obs[1::2]
    if int(rows[29][6:28][::-1], 2) != UPPER:
        raise AssertionError("missing upper receiver")

    def pulse(offset, start):
        return next((t for t in range(start, end+1)
                     if all(rows[t][offset+k] == "0" for k in (0, 3, 15, 16))), None)

    upper, lower = pulse(13, 29), pulse(0, 0)
    trace = "".join(w[4] for w in seen)
    hit = first_end(trace, "00")
    spatial = next((t for t, w in enumerate(seen) if w[:4] == "0011"), None)
    if hit != first_break(trace):
        raise AssertionError("clock")
    s = scan(0, tape)
    k, why = verify_source(s)
    if why == "empty":
        if upper is None or (lower, hit, spatial) != (upper+26, upper+56+26*n, upper+57+26*n):
            raise AssertionError(("bad positive", s, upper, lower, hit, spatial))
    else:
        shield = int(rows[38][19:][::-1], 2)
        if (any(t is not None for t in (upper, lower, hit, spatial))
                or shield % 1024 != 0x25A or shield >> 10 not in SHIELD):
            raise AssertionError(("bad negative", s, upper, lower, hit, spatial))
    return Reading(s, why, k, upper, lower, hit, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape", nargs="?", default="010000")
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    p.add_argument("--all", action="store_true")
    args = p.parse_args()
    if args.all:
        from collections import Counter
        from research.forward_loom_bobbin.suffix.forward_loom_bobbin_suffix import pack
        records = [replay(args.station, pack(0, s), backend=args.backend) for s in inputs()]
        print("outcomes", Counter(r.source for r in records))
        print("upper catches", Counter(r.upper for r in records))
        print("backends", Counter(r.backend for r in records))
    else:
        print(replay(args.station, args.tape, backend=args.backend))
