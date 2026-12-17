"""Counter words on one Rule 30 pin. Each reload installs a fresh orbit."""
from argparse import ArgumentParser

from research.moving_reel.spool.moving_reel_spool import Pass, orbit
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def word(s):
    return (0,)*(1 << s.x)+(1,)*(1 << s.y)+(2+s.pc,)


def frames(program, w):
    """A fixed template per instruction and letter. No register tests."""
    stop = len(program)+2
    data = [v for x in w for v in (None, x)]+[None, None]
    if w:
        op, *args = program[w[-1]-2]
        if op != "halt":
            widths = {"incX": (4, 2), "incY": (2, 4),
                      "decX": (1, 2), "decY": (2, 1)}[op]
            for x in w[:-1]:
                data.extend([x]*widths[x])
            data.extend([2+args[0], 2+args[-1]])
    return data+[stop, stop]


def reload(program, w, backend="auto", *, full=False):
    data = frames(program, w)
    assert len(data) <= 6*len(w)+4
    stop = len(program)+2
    name, read = orbit(stop, data, backend, full=full)
    assert read[1:2*len(w)+2:2] == tuple(w)+(None,)
    selected = tuple(x for x in read[::2] if x is not None)
    assert selected[-1] == stop and stop not in selected[:-1]
    return Pass(name, len(data), selected[:-1])


def replay(program, start, count, backend="auto", *, full=False):
    """Only the received word is fed back. Cross-check the source afterwards."""
    validate(program, start)
    w = word(start)
    s = start
    for _ in range(count):
        p = reload(program, w, backend, full=full)
        expected = () if program[s.pc][0] == "halt" else word(s.step(program))
        assert p.result == expected
        yield p
        w = p.result
        if not w:
            return
        s = s.step(program)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--passes", type=int, default=5)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    init = State(0, args.x, args.y)
    for i, turn in enumerate(replay(EXAMPLE, init, args.passes, full=args.full)):
        print("Separate installation", i, turn)
