"""Send a computed AND to an unbounded-distance digit of the previous count.

The selected digit level is an installation parameter. Width is linear
in the digit weight for fixed input length, exponential in the level.
The ordinary and diagnostic runs use identical finite initial patches.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_bridge as bridge
from research.general.lamp_stop import carrier29_rim_duet_checker as checker
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Run(NamedTuple):
    engine: str
    tap: int
    charges: int
    gate: int
    contact: int
    word: str
    digit: int
    destination: int
    result: int
    tick: int


def tap(level, backend="auto"):
    """First changed ray of the fixed two-tick reference clock."""
    if level < 0:
        raise ValueError("negative level")
    ticks = 2 << level
    _, (raw,) = sample(Row("10", -2, "0", "10"),
                       [(ticks, -ticks-2, 2*ticks+1)], backend)
    return next(j for j, c in enumerate(raw[::-1]) if c != str(int(j == 0)))


def weight(level):
    d, r = 0, 26
    for i in range(level+1):
        if r % 2:
            d += 1 << i
            r += 29
        r //= 2
    return 2*d+1


def layout(level, bits, p, q):
    if level < 2 or p not in (0, 1) or q not in (0, 1):
        raise ValueError("choose level at least two and operands in {0, 1}")
    slots = binary(bits)*(2 << level)
    slots += "0"*(-len(slots) % 7)
    n = weight(level)
    code = (route.fan.PAD*2 + route.fan.FAN[1]
            + "".join(route.GATE[c] for c in (1, p, 1, q, 1, 1))
            + pair.USE*n + pair.RELEASE + route.fan.PAD*2)
    return slots, n, code, 6852+481*n, 5046+344*n


def board(level, bits, p, q, payload=0, *, backend="auto"):
    """Install everything from the level and literals, without tallies."""
    if payload not in (0, 1):
        raise ValueError("invalid destination bit")
    slots, _, code, width, duration = layout(level, bits, p, q)
    east = pair.counter.board(slots)
    phase = 23+5*len(slots)
    j = tap(level, backend)
    # Orient a hot trit as 1 and a warm trit as 2 in the native inverse.
    west = bridge._restore(str(payload)+"0"*j+"1", 453, "12", False)
    west += f"{checker.CONVERTER:0589b}"
    # Combine the quiet Q intervals before the converter into one inverse.
    west = bridge._undo(west, phase+code.count("0"), 6+488*len(slots)+duration+976, False)
    strip = pair.field(code, phase % 29)
    if len(strip) != width+1430:
        raise AssertionError("wrong frame width")
    return Row(west+strip+east.data, -1-len(west)-len(strip), "0", east.right)


def observe(level, bits, p, q, payload=0, *, edit=False, backend="auto"):
    slots, n, _, width, duration = layout(level, bits, p, q)
    x = board(level, bits, p, q, payload, backend=backend)
    j = tap(level, backend)
    r = 2+width+2019
    boot = 6+488*len(slots)
    a = p & q
    delay = slots.count("1")
    gate = boot+4329+29*delay
    k = delay+n*a
    base = boot+duration+976
    start = base+453
    t = start+58*(k//2)+52*(k % 2)
    last = t+j//2+2
    col = j+int(j % 2 == 0)
    # The single optional intervention is on the generated command
    # between the physical contact and the launch of the four-cell packet.
    flip = (t+1, t+1-r) if edit else None
    output = (last, last-r-col, 1)
    scans = [(s, s-r+1, 2) for s in range(base, t)]
    commands = [(s, s-5891, 1) for s in range(boot+4329, gate+1, 29)]
    windows = [(s, s-r-j-1, j+4) for s in (start, t, t+1, t+2)]
    keys = sorted(set(scans+commands+windows+[output]))
    engine, raw = sample(x, keys, backend, flip=flip)
    found = dict(zip(keys, raw, strict=True))
    if [found[u] for u in commands] != ["0"]*delay+[str(a)]:
        raise AssertionError("wrong physical AND or early high")
    if any(min(int(found[u], 2), 2) != 2-i % 2 for i, u in enumerate(scans)):
        raise AssertionError("checkerboard disturbed early")
    ready, cell, launch, packet = (found[u] for u in windows)
    d = bits.count("1") % 2
    if ready[:-2] != str(payload)+"0"*j+"1" or cell[1:-1] != str(d)+"0"*(j-1)+"1"+str(a):
        raise AssertionError((ready, cell))
    if launch[-3] != str(1-a) or packet[-7:-3] != "110"+str(a ^ edit):
        raise AssertionError((launch, packet))
    b = int(cell[0])
    answer = (b ^ int((j-6)//2 % 2 == 0) ^ ((a ^ edit) & (1-d)) if j % 2 == 0
              else d ^ ((j-5)//2 % 2) ^ a ^ edit)
    if int(found[output]) != answer:
        raise AssertionError((found[output], answer))
    return Run(engine, j, n, a, t, packet[-7:-3][::-1], d, b, answer, last)


def update(bits, p, q, *, backend="auto"):
    """Check the computed AND, high sum and next physical XOR together."""
    slots, n, _, width, duration = layout(2, bits*3, p, q)
    x = board(2, bits*3, p, q, 1, backend=backend)
    r = 2+width+2019
    boot = 6+488*len(slots)
    a = p & q
    delay = slots.count("1")
    k = delay+n*a
    t = boot+duration+1429+58*(k//2)+52*(k % 2)
    gate = boot+4329+29*delay
    windows = [(gate, gate-5891, 1), (t, t-r+1, 2), (t+2, t-r-2, 4),
               (t+5, t-r-2, 4), (t+6, t-r-1, 2)]
    engine, (command, contact, packet, first, second) = sample(x, windows, backend)
    m = bits.count("1")
    if int(command) != a or min(int(contact, 2), 2) != 2*a or packet[::-1] != f"{a}011":
        raise AssertionError((command, contact, packet))
    if first != f"{(m+a)//2 % 2}{1-m%2}{1-a}{1-a}":
        raise AssertionError(("high", m, a, first))
    if second != f"{1-m//2 % 2}{(m+a)%2}":
        raise AssertionError(("low", m, a, second))
    return engine, t, first, second


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("level", type=int)
    parser.add_argument("bits")
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("--payload", type=int, default=0)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.update:
        if args.level != 2 or args.edit or args.payload:
            parser.error("--update takes level 2 and no edit or payload")
        return print(update(args.bits, args.p, args.q, backend=args.backend))
    print(observe(args.level, args.bits, args.p, args.q, args.payload,
                  edit=args.edit, backend=args.backend))


if __name__ == "__main__":
    main()
