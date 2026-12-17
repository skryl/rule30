"""Monitor one two-counter instruction continuously and read a live successor."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.moving_reel.ballot.moving_reel_ballot import encode
from research.moving_reel.needle.moving_reel_needle import frames, word
from research.moving_reel.spool.moving_reel_spool import code
from research.general.orbits.orbits import first, sample
from research.two_ray.overview.two_ray import EXAMPLE, State, validate

HEADER = "01."


def gate(program, w):
    """Remove a mandatory token at one edge. No zero or branch decision."""
    q = w[-1]-2
    op, *args = program[q]
    x = op == "decX"
    options = [str(int(program[r][0] != "halt")) for r in args] or ["0"]
    bank = w[1:-1] if x else w[:-2]
    return "".join(options[0] if a == int(not x) else "." for a in bank)+options[-1]


def tape(program, w):
    width = (len(program)+3).bit_length()+1
    return gate(program, w)+HEADER+"".join(code(width, b) for b in frames(program, w))


class Report(NamedTuple):
    backend: str
    slots: int
    alarm: int | None
    result: tuple[int, ...] | None


def read(program, stream):
    """Find the first header, then take even frames until the end symbol."""
    i = stream.index(HEADER)+len(HEADER)
    stop = len(program)+2
    width = (stop+1).bit_length()+1
    letters = []
    while i+width <= len(stream):
        frame = stream[i:i+width]
        if frame[0] == "1":
            value = int(frame[1:][::-1], 2)
            if value == stop:
                return tuple(letters)
            letters.append(value)
        i += 2*width
    raise AssertionError("missing end symbol")


def run(program, w, backend="auto", *, full=False):
    slots = tape(program, w)
    row = encode(slots, full=full)
    limit = 143*len(slots)+163
    name, hit = first(row, "0011", limit, backend, site=-2)
    dates = [(143*i+d, x, 1) for i in range(len(slots))
             for d, x in ((0, 9), (132, 5), (132, 3))]
    data = sample(row, dates, backend)[1]
    seen = []
    marker = False
    for i, digit in enumerate(slots):
        stored, present, bit = data[3*i:3*i+3]
        assert int(stored) == marker
        seen.append(bit if present == "1" else ".")
        assert seen[-1] == digit
        if digit == "0" and not marker:
            assert hit == 143*i+163
            return Report(name, len(slots), hit, None)
        marker |= digit == "1"
    assert hit is None
    return Report(name, len(slots), None, read(program, "".join(seen)))


def replay(program, s, backend="auto", *, full=False):
    validate(program, s)
    r = run(program, word(s), backend, full=full)
    t = s.step(program)
    if program[t.pc][0] == "halt":
        assert r.alarm is not None
    else:
        assert r.result == word(t)
    return r


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pc", type=int, default=0)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(EXAMPLE, State(args.pc, args.x, args.y), full=args.full))
