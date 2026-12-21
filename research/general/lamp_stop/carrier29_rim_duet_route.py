"""An unknown counter date, a physical two-input selector and two arms.

Each possible input popcount has an independent pair of two-bit commands.
The first marker chooses which of the two reaches the fixed receiver.
The loaded raw configuration uses the bits and the table directly.
"""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_fan as fan
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

GATE = ("01110001110001111", "00011100011101111")
BOOT = 55245
WIDTH = 77332
SHIFT = WIDTH-BOOT


class Result(NamedTuple):
    engine: str
    selector: int | None
    tick: int | None
    command: int | None
    reply: int | None
    following: int | None


@cache
def selector(a, b):
    """The two literals occupy disjoint parts of this word."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two selector bits")
    code = (fan.PAD*2 + fan.FAN[a] + GATE[b] + pair.USE*150
            + pair.RELEASE + fan.PAD*3)
    word = pair.field(code, 23)
    assert len(word) == WIDTH and code.count("0") % 29 == 0
    return word


def board(bits, a, b, commands, fire=True):
    """The entire table and both arms are prepared before evolution."""
    n = len(binary(bits))
    commands = tuple(commands)
    if len(commands) < 2*(n+1):
        raise ValueError("supply two commands for every possible input popcount")
    slots = "1"*(68*n) + bits*300 + "0"*(38*n)
    east = pair.counter.board(slots, fire)
    cells = fan.memory("0"*(2*n), commands)
    table = "".join(fan.cell(int(bit)) for bit in reversed(cells))
    west = table+selector(a, b)
    return Row(west+east.data, SHIFT-1-len(west), fan.cell(1)[::-1], east.right)


def observe(bits, a, b, commands, *, fire=True, edit=False, backend="auto"):
    """Scan both first-hit words at all times from zero.

    The diagnostic flips the first input gate after sampling it. The
    ordinary path has no intervention. Every query starts from the
    identical raw board with the same optional diagnostic.
    """
    commands = tuple(commands)
    x = board(bits, a, b, commands, fire)
    if edit and not fire:
        raise ValueError("there is no live gate on the disabled path")
    n = len(bits)
    k = 150*(46*n+2*bits.count("1"))
    gates = [(1025+29*i, 21618+29*i, 1) for i in range(k+1)]
    changes = [gates[-1][:2]] if edit else []
    last = BOOT+fan.TICK+4*fan.WIDTH*(48*n+1)
    hits = []
    for bit, pattern in enumerate(fan.FIRST):
        engine, t = first(x, pattern, last, backend, site=fan.SITE, flips=changes)
        if t is not None:
            hits.append((t, bit))
    if not fire:
        if hits:
            raise AssertionError(("unexpected reply", hits))
        return Result(engine, None, None, None, None, None)
    if not hits:
        raise AssertionError("missing first answer")
    t, reply = min(hits)
    probes = [(2043+29*k, 21291+29*k, 1), (t, fan.PIN, 1),
              (t+445, -606, 1), (t+2639, fan.SECOND, 1)]
    engine, raw = sample(x, gates+probes, backend, flips=changes)
    if raw[:-4] != ["0"]*k+[str(a)]:
        raise AssertionError("incorrect prehistory at first gate")
    inverse, data, contact, following = map(int, raw[-4:])
    flag = 1-inverse
    index = 2*bits.count("1")+flag
    p, q = map(int, commands[index])
    expected = BOOT+fan.TICK+4*fan.WIDTH*(46*n+index)
    result = Result(engine, flag, t, index, data, following)
    if (flag != ((1-(a ^ int(edit))) & b) or t != expected or data != p
            or reply != p or contact != 1-p or following != ((1-p) & q)):
        raise AssertionError((result, expected, commands[index]))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("commands", nargs="+")
    parser.add_argument("--silent", action="store_true")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(observe(args.bits, args.a, args.b, args.commands,
                  fire=not args.silent, edit=args.edit, backend=args.backend))


if __name__ == "__main__":
    main()
