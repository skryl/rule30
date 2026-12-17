"""Two single-cell Queue inputs produce AND and XOR in 20 ticks."""
from argparse import ArgumentParser

from research.compass_queue.flare_growth_switch.compass_queue_flare_growth_switch import commands
from research.forward_loom.switch.forward_loom_switch import build, controller, evaluate, invert, plate, west
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


def switches(u):
    binary(u)
    gate = (0, 2, 0 if len(u) % 4 == 1 else 2)
    return build([gate]+commands("00"+u))


def inputs(b, c):
    if b not in (0, 1) or c not in (0, 1):
        raise ValueError("supply two bits")
    return 0x3eb91e+64*b+c


def cut(ops):
    return 16+2717*len(ops)


def row(ops, b, c, *, through=None):
    if len(ops) < 4 or set(ops)-set("scm"):
        raise ValueError("at least four raw switch letters are required")
    d = 20+5434*len(ops)
    width = 143*(d+1)+143-39*d % 143-d
    if through is not None:
        if through < d:
            raise ValueError("the horizon must include the command")
        width = min(width, 10+through-d)
    start = 8-d-width
    body = invert(controller(ops), 20)+plate(124-40*20, 28)
    data = west(d, width)+body+bits(inputs(b, c), 22)
    if start+width+len(body) != cut(ops):
        raise AssertionError("misplaced inputs")
    return Row(data, start, plate(116-39*d+start-143, 143)[::-1])


def replay(ops, b, c, backend="auto"):
    d = 20+5434*len(ops)
    horizon = d+60
    x = row(ops, b, c, through=horizon)
    alarms = [(t, -2, 4) for t in range(horizon+1)]
    indicator = 20, cut(ops)-6, 3
    windows = sorted(alarms+[indicator])
    mode, cells = sample(x, windows, backend)
    v = dict(zip(windows, cells, strict=True))
    if v[indicator][::2] != f"{b^c}{b&c}":
        raise AssertionError(("half adder", v[indicator]))
    first = next((t for t, j, w in alarms if v[t, j, w] == "0011"), None)
    end = evaluate(ops, (1, 2, 0)[b+c])
    if first != (d+16 if end == 0 else None):
        raise AssertionError((first, end))
    return mode, end, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="?", default="ssss")
    args = parser.parse_args()
    for x in range(2):
        for y in range(2):
            print(x, y, replay(args.ops, x, y))
