"""Both edits restore the packet after either edit alone suppressed it."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, tick, verify_safe
from research.watch_head_canal.lane.watch_head_canal_lane import hop
from research.watch_head_canal.runway_full.watch_head_canal_runway_full import K, T, upper

TRIALS = {
    "10": ((818, 18), (7090, 8)),
    "11": ((770, 24), (7058, 5)),
}


@lru_cache(maxsize=1)
def common():
    """Read the shared part of the verified cone. No C++ backend is needed."""
    file = REPO_ROOT.joinpath("Rule30")/"WatchHeadCanalRunwayStart.lean"
    source = file.read_text()
    match = re.search(r"^def initial : Nat := forkNat% (0x[0-9a-f]+)$", source, re.M)
    if match is None:
        raise AssertionError("packed word missing")
    word = int(match[1], 16)
    if word >> (2*T) != upper("10"):
        raise AssertionError("wrong reference")
    return word % (1 << (2*T))


def replay(tape, earlier=False, later=False, n=0):
    if tape not in TRIALS or n < 0:
        raise ValueError("expected 10 or 11 and a nonnegative extra distance")
    x = common() | upper(tape) << (2*T)
    samples = []
    u = 0
    for (date, site), edit in zip(TRIALS[tape], (earlier, later), strict=True):
        for _ in range(u, date):
            x = hop(x)
        samples.append(x >> (2*T+site) & 1)
        x ^= int(edit) << (2*T+site)
        u = date
    for _ in range(u, T):
        x = hop(x)
    for i in range(36143):
        if (x >> (36142-i) & 1) != (COLUMNS[i % 533] >> 2 & 1):
            raise AssertionError("lost western wall")
    x >>= 36143
    k, p = 0, 2
    for d in range(801):
        while True:
            if p == 11 and x & 65535 == PACKET:
                return tuple(samples), k, d, T+d+129*(K+n-k)
            if p == 0 and x & 2047 in SAFE:
                return tuple(samples), k, d, None
            c = CLOCK >> p & 1
            if c or not x & 1:
                break
            if k >= 3:
                raise AssertionError("no qualifying station")
            x = (x << 41) | sum((COLUMNS[40-i] >> p & 1) << i for i in range(41))
            k, p = k+1, (p+1) % 13
        x, p = tick(x, c), (p+1) % 13
    raise AssertionError("neither packet nor lock")


def scan(tape, earlier=False, later=False, n=0, backend="auto"):
    """Independently check the complete launch and absolute detector."""
    from research.general.orbits.orbits import first
    from research.watch_head_canal.runway_full.watch_head_canal_runway_full import Q, TIME, install

    _, row = install(tape, n, backend)
    flips = [(t, Q+41*n+t+j) for (t, j), flag in
             zip(TRIALS[tape], (earlier, later), strict=True) if flag]
    return first(row, "01", max(TIME.values())+129*n, backend, flips=flips)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", choices=TRIALS)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--scan", action="store_true",
                        help="scan every tick on the complete patch through the last ordinary hit")
    args = parser.parse_args()
    verify_safe()
    print("Reference edits at (tick, moving offset)", TRIALS[args.tape])
    for a, b in product((0, 1), repeat=2):
        samples, k, d, report = replay(args.tape, a, b, args.extra)
        print("Flips", a, b, "original bits at edits", samples, "B minus", 41*k,
              "at", T+d, "first 01" if report else "lock", report, flush=True)
        if args.scan:
            engine, observed = scan(args.tape, a, b, args.extra)
            print(engine, "observed first", observed, flush=True)
            if observed != report:
                raise AssertionError("detector disagrees with relay prediction")
