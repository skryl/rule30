"""One live cell drives a three-state Rule 30 register.

Replay starts at the sample row, before the 15-tick conversion.
The moving Queue and its earlier inverse preparation are proved in Lean.
"""
from argparse import ArgumentParser

from research.forward_loom.switch.forward_loom_switch import OPS, controller, evaluate, invert, plate, west
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


def contact(ops):
    return 23+2717*len(ops)


def row(ops, bit, suffix="", *, through=None):
    if bit not in (0, 1) or len(ops) < 3 or set(ops)-set(OPS):
        raise ValueError("a bit and at least three raw switch letters are required")
    d = 15+5434*len(ops)
    width = 143*(d+1)+143-39*d % 143-d
    if through is not None:
        if through < d:
            raise ValueError("the sample horizon must include the command")
        width = min(width, 10+through-d)
    start = 8-d-width
    body = invert(controller(ops), 15)+plate(124-40*15, 21)+bits(202, 9)
    data = west(d, width)+body+str(int(bit))+binary(suffix)
    if start+width+len(body) != contact(ops):
        raise AssertionError("misplaced input")
    return Row(data, start, plate(116-39*d+start-143, 143)[::-1])


def replay(ops, bit, suffix="", backend="auto"):
    d = 15+5434*len(ops)
    horizon = d+60
    x = row(ops, bit, suffix, through=horizon)
    alarms = [(t, -2, 4) for t in range(horizon+1)]
    indicator = 15, contact(ops)-11, 1
    windows = sorted(alarms+[indicator])
    mode, cells = sample(x, windows, backend)
    v = dict(zip(windows, cells, strict=True))
    if v[indicator] != str(int(bit)):
        raise AssertionError(("probe", v[indicator]))
    first = next((t for t, j, w in alarms if v[t, j, w] == "0011"), None)
    end = evaluate(ops, 1-int(bit))
    if first != (d+16 if end == 0 else None):
        raise AssertionError((first, end))
    return mode, end, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="?", default="ssss")
    parser.add_argument("--suffix", default="")
    args = parser.parse_args()
    for b in (0, 1):
        print(b, replay(args.ops, b, args.suffix))
