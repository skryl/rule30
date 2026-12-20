"""A fixed, eight-tick alarm for several kinds of Rule 30 arithmetic.

Only the raw run and a rolling eight-bit comparison determine a match.
The separate numerical decoder uses a timestamp. A finite negative
replay carries no all-time guarantee by itself. See CLOCK_VERTICAL.md.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_clock_rail as rail
from research.general.grid_revisit import grid_revisit_clock_rail_counter as counter
from research.general.grid_revisit import grid_revisit_clock_rail_restart as restart
from research.general.orbits.orbits import EXE, first, sample

WORD = "01101101"
SITE = -6
PERIOD = 10695


def idle():
    """One full temporal period of a fixed column of the idle field."""
    v = rail.phases()
    return "".join(str(v[t % 15] >> (t % 713) & 1) for t in range(PERIOD))


def slots():
    """Earliest starts for 7-bit words, indexed with the earliest bit low."""
    wave = idle()
    loop = wave+wave[:6]
    return tuple(loop.index(f"{w:07b}"[::-1]) for w in range(128))


@dataclass(frozen=True)
class Scan:
    engine: str
    site: int
    through: int
    start: int | None
    controls: str | None = None

    @property
    def end(self):
        return None if self.start is None else self.start+len(WORD)-1


def watch(row, through, *, site=SITE, backend="auto", flip=None, controls=()):
    """Inspect every eight-tick window through the final tick, inclusive."""
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    engine, end = first(row, WORD, through, backend, site=site, vertical=True, flip=flip)
    start = None if end is None else end-(len(WORD)-1)
    # Optional diagnostics do not feed the detector.
    raw = None
    if controls:
        _, bits = sample(row, [(*pin, 1) for pin in controls], backend, flip=flip)
        raw = "".join(bits)
    return Scan(engine, site, through, start, raw)


def adaptive(program, a, *, backend="auto", flip=None):
    """Arithmetic with live tests. An optional edit flips one test result."""
    g, row = restart.install(program, a, e=44)
    pins = tuple(restart.controls(program, g.s))
    if flip is not None and flip not in range(len(pins)):
        raise ValueError("expected a test index inside the script")
    return watch(row, g.r+232, backend=backend, controls=pins,
                 flip=None if flip is None else pins[flip])


def parity(program, a, *, backend="auto"):
    """Zero test on a legal parity-counter program."""
    from research.general.grid_revisit import grid_revisit_clock_rail_parity
    g, row = grid_revisit_clock_rail_parity.install(program, a, e=44)
    return watch(row, g.r+232, backend=backend)


def arithmetic(program, threshold=None, *, inhibit=False, backend="auto"):
    """Threshold or shorter zero-only installation on a legal +, -, . script."""
    if threshold is not None and threshold < 0:
        raise ValueError("expected a nonnegative threshold")
    repeat, c = (78, 44) if threshold is None else (218, 218*threshold+44)
    g, row = counter.install(program, c=c, repeat=repeat, inhibit=inhibit)
    return watch(row, g.r+232, backend=backend)


def read(length, threshold, start):
    """External decoder for a positive report in the 218-copy installation."""
    g = counter.layout(218*length, 218*threshold+44)
    delta = g.r-1913-start
    if not (0 <= delta <= PERIOD*threshold+1536 and delta % PERIOD < 1537):
        raise ValueError("time outside all accepted count windows")
    return threshold-delta//PERIOD


def neighbor(a, b, scale=1, *, backend="auto"):
    """Two literal neighboring bits activate the same pattern at site zero."""
    row = rail.install(a, b, scale)
    return watch(row, 42+111180*scale+7, site=0, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    live = sub.add_parser("adaptive", help="run a script with live tests")
    live.add_argument("program", help="legal instruction string over +-.?!10")
    live.add_argument("a", type=int, choices=(0, 1))
    live.add_argument("--flip", type=int, help="diagnostic edit to a zero-based test pin")
    low = sub.add_parser("parity", help="zero test with a live parity digit")
    low.add_argument("program", help="legal script over +-.~OEoe")
    low.add_argument("a", type=int, choices=(0, 1))
    basic = sub.add_parser("arithmetic", help="zero or threshold test")
    basic.add_argument("program", help="legal instruction string over +-.")
    basic.add_argument("--threshold", type=int)
    basic.add_argument("--inhibit", action="store_true")
    pair = sub.add_parser("neighbor", help="read two input bits at arbitrary range")
    pair.add_argument("a", type=int, choices=(0, 1))
    pair.add_argument("b", type=int, choices=(0, 1))
    pair.add_argument("--scale", type=int, default=1)
    args = parser.parse_args()
    if args.action == "adaptive":
        print(adaptive(args.program, args.a, flip=args.flip))
    elif args.action == "parity":
        print(parity(args.program, args.a))
    elif args.action == "arithmetic":
        scan = arithmetic(args.program, args.threshold, inhibit=args.inhibit)
        print(scan)
        if scan.start is not None and args.threshold is not None:
            print("External count", read(len(args.program), args.threshold, scan.start))
    else:
        print(neighbor(args.a, args.b, args.scale))
