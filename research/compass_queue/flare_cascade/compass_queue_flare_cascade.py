"""Three single-cell Queue inputs select an ordinary Switch packet in 22 ticks."""
from argparse import ArgumentParser
from itertools import product

from research.forward_loom.switch.forward_loom_switch import build, controller, evaluate, invert, plate, west
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


def switches(w, delay=0):
    u = binary(w)[3:]
    if delay < 0:
        raise ValueError("delay must be nonnegative")
    copy = (0, 1, 2)
    gate = (1, 0 if len(w) % 3 else 1, 0)
    commands = [(0, 0, 0) if (j % 3 or len(w) % 3) and b == "1" else copy
                for j, b in enumerate(u)]
    return build([copy]*delay+[gate, copy]+commands)


def prefix(w):
    return tuple(map(int, binary(w)[:3].ljust(3, "0")))


def alarm(w, delay=0):
    return evaluate(switches(w, delay), value(*prefix(w))) == 0


def inputs(a, b, c):
    if any(i not in (0, 1) for i in (a, b, c)):
        raise ValueError("supply three bits")
    return 0xf313b048bf ^ (2048*a+32*b+c)


def value(a, b, c):
    return 2 if b or c else a


def cut(ops):
    return 16+2717*len(ops)


def row(ops, a, b, c, *, through=None):
    if len(ops) < 5 or set(ops)-set("scm"):
        raise ValueError("at least five raw switch letters are required")
    d = 22+5434*len(ops)
    width = 143*(d+1)+143-39*d % 143-d
    if through is not None:
        if through < d:
            raise ValueError("the horizon must include the command")
        width = min(width, 10+through-d)
    start = 8-d-width
    body = invert(controller(ops), 22)+plate(124-40*22, 30)
    data = west(d, width)+body+bits(inputs(a, b, c), 40)
    if start+width+len(body) != cut(ops):
        raise AssertionError("misplaced inputs")
    return Row(data, start, plate(116-39*d+start-143, 143)[::-1])


def replay(ops, a, b, c, backend="auto"):
    d = 22+5434*len(ops)
    horizon = d+60
    x = row(ops, a, b, c, through=horizon)
    alarms = [(t, -2, 4) for t in range(horizon+1)]
    indicator = 22, cut(ops)-6, 3
    windows = sorted(alarms+[indicator])
    mode, cells = sample(x, windows, backend)
    v = dict(zip(windows, cells, strict=True))
    if v[indicator][::2] != f"{b|c}{(1-a)*(1-b)*(1-c)}":
        raise AssertionError(("register", v[indicator]))
    first = next((t for t, j, w in alarms if v[t, j, w] == "0011"), None)
    end = evaluate(ops, value(a, b, c))
    if first != (d+16 if end == 0 else None):
        raise AssertionError((first, end))
    return mode, end, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suffix", nargs="?", default="")
    args = parser.parse_args()
    for triple in product(range(2), repeat=3):
        print(triple, replay(switches("000"+args.suffix), *triple))
