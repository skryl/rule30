"""Scan independent Boolean pairs for a common high using a fixed Rule 30 alarm."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse_post as post
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


A = ("000101000111110001010", "000101011101000110001")
B = ("111010001111100010100011111", "001111100010101110100011111")
SUFFIX = echo.field("00010000"+echo.TERMINATOR+post.GAIN*3)
WIDTH = 976
START = -683


def record(a, b):
    """One ordinary 976-cell strip in increasing physical site order."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two binary inputs")
    return (A[a]+B[b]+SUFFIX)[::-1]


def _load(a, b):
    if len(a) != len(b) or set(a+b)-{"0", "1"}:
        raise ValueError("expected two binary strings of equal length")
    return "".join(record(int(x), int(y)) for x, y in zip(a, b))


def finite(a, b):
    """Two common exteriors. Input j=0 is nearest the detector."""
    data = _load(a, b)+echo.field("0"*((6+6*len(a)) % 10))[::-1]
    return Row(data, START, echo.STOCK, echo.toggle.install().right)


def stream(a, b, tail_a="0", tail_b="0"):
    """A finite prefix followed by repeating code pairs, with no input padding."""
    data = _load(a, b)
    tail = _load(tail_a, tail_b)
    if not tail:
        raise ValueError("the repeating part must be nonempty")
    return Row(data, START, echo.STOCK, tail)


class Scan(NamedTuple):
    engine: str
    ticks: int
    matches: tuple[int, ...]
    clock: str


def scan(row, limit, backend="auto"):
    """Sample all 25 detector sites at every tick, plus the fixed heartbeat."""
    if limit < 0:
        raise ValueError("expected a nonnegative record horizon")
    ticks = 648+limit*post.PERIOD+1445
    engine, words = sample(row, ((t, -795, 32) for t in range(ticks)), backend)
    return Scan(engine, ticks, tuple(t for t, w in enumerate(words) if w.startswith(post.MARK)),
                "".join(w[-1] for w in words[648+1444::post.PERIOD]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("--repeat", nargs=2, metavar=("A", "B"))
    parser.add_argument("--limit", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    row = (stream(args.a, args.b, *args.repeat) if args.repeat else finite(args.a, args.b))
    limit = len(args.a) if args.limit is None else args.limit
    result = scan(row, limit, args.backend)
    print(result.engine, "ticks", result.ticks, "sites -795 through -771")
    print("alarm ticks in sample", result.matches, "site -764", result.clock)


if __name__ == "__main__":
    main()
