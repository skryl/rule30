"""A retained Rule 30 label selects a second counter test."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.moving_reel.ballot.moving_reel_ballot import encode
from research.moving_reel.needle.moving_reel_needle import word
from research.moving_reel.spool.moving_reel_spool import code
from research.general.orbits.orbits import first, sample
from research.two_ray.overview.two_ray import State, validate

EXAMPLE = (("decX", 1, 2), ("decY", 0, 0), ("decY", 0, 3), ("halt",))


def table(program, pc):
    """Check the local table shape without testing either counter."""
    a, n, z = program[pc]
    b, r, again = program[n]
    c, same, h = program[z]
    if ((a, b, c) != ("decX", "decY", "decY") or r != again or r != same
            or program[r][0] == "halt" or program[h][0] != "halt"):
        raise ValueError("expected Hinge.Pair")
    return n, z, r


def tape(program, w):
    _, _, r = table(program, w[-1]-2)
    bank = w[:-1]
    xs = "".join("1" for a in bank[1:] if a == 0)+"."
    ys = "".join("1" for a in bank[:-1] if a == 1)+"0"
    old = [b for a in w for b in (None, a)]+[None, None]
    stop = len(program)+2
    width = (stop+1).bit_length()+1
    raw = old+list(bank)+[2+r, 2+r, stop, stop]
    return xs+ys+"".join(code(width, x) for x in raw)


class Report(NamedTuple):
    backend: str
    label: int
    handoff: int
    second: int
    alarm: int | None
    result: tuple[int, ...] | None


def replay(program, s, backend="auto", *, full=False, edit=False):
    validate(program, s)
    n, z, r = table(program, s.pc)
    w = word(s)
    slots = tape(program, w)
    row = encode(slots, full=full)
    end = 143*len(slots)+163
    name, alarm = first(row, "0011", end, backend, site=-2)
    dates = [(143*i+d, x, 1) for i in range(len(slots))
             for d, x in ((0, 9), (132, 5), (132, 3))]
    data = sample(row, dates, backend)[1]
    stream = "".join(b if a == "1" else "." for a, b in zip(data[1::3], data[2::3]))
    i = stream.index(".")
    assert data[3*i] == data[3*(i+1)]
    label = n if data[3*i] == "1" else z
    assert label == s.step(program).pc
    gate = len(w)-1
    assert stream[:gate] == slots[:gate] and stream[gate-1] == "0"
    t = s.step(program).step(program)
    result = None
    if program[t.pc][0] == "halt":
        assert alarm == 306
        if edit:
            assert first(row, "0011", end, backend, site=-2, flip=(275, 9))[1] is None
    else:
        assert alarm is None and stream == slots
        assert data[3*(gate-1)] == "1"
        stop = len(program)+2
        width = (stop+1).bit_length()+1
        received = stream[gate:]
        assert len(received) == (3*len(w)+5)*width
        raw = [int(received[k+1:k+width][::-1], 2) if received[k] == "1" else None
               for k in range(0, len(received), width)]
        assert raw[1:2*len(w)+2:2] == list(w)+[None]
        out = tuple(a for a in raw[::2] if a is not None)
        assert out == word(t)+(stop,)
        result = out[:-1]
    return Report(name, label, 143*i, 143*(i+1), alarm, result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(EXAMPLE, State(0, args.x, args.y), full=args.full, edit=args.edit))
