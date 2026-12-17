"""Physical Reel input, generated tape and all-tick stationary alarm.

Replay the first window on an exact Rule 30 cone. Later complete moving
returns use Bank.echo in Lean. The short first-slot return is also directly
replayable without constructing those large cones.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.four_signed.compass_four_signed import inverse
from research.flare.first.flare_first import bit, step
from research.flare.pin.flare_pin import KEY as PIN_KEY, place, prepare
from research.general.orbits.orbits import first, sample
from research.penta.splice.penta_splice import CLOCK, KEY, PACKET, bits
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


def date(n):
    return 65*(n+1)+15


def east(n):
    return place(date(n))+4+27*(n+1)


def deadline(n):
    return date(n)+2*place(date(n))-3


def exponent(n):
    """A sufficient common period is 2**exponent(n) in the east-moving frame."""
    return deadline(n).bit_length()+(east(n)+9+deadline(n))//2


def load(v, backend="auto"):
    """Use each operand once as a command literal, without evaluating the tag system."""
    n = len(binary(v))
    # The last 15-tick plate is shared between both output values.
    plate = prepare(CLOCK+(PACKET[0] << 19), 15)
    length = east(n)-92*(n+1)
    tape = "".join(str(plate[j+place(15)+4]) for j in range(-length, 0))

    def put(q, width=19):
        return inverse(13, tape+bits(_evolve(q, 13), width), backend)

    for mode, b in reversed([(1, int(c)) for c in v]+[(0, 0)]):
        for _ in range(3):
            tape = put(CLOCK)
        tape = put(KEY[mode]+(2 << 16), 18)[:-2]
        tape = put(CLOCK+(b << 18))
    assert len(tape) == east(n)
    return Row(tape+bits(PACKET[0], 8), 0, "".join(str(bit(37-i)) for i in range(143)))


def changes(v, replacement):
    """Toggle the three copies immediately after the two parent reads."""
    if len(binary(v)) != len(binary(replacement)):
        raise ValueError("replacement width mismatch")
    return [(65*i+3, east(len(v))-27*i+d) for i, (b, c) in enumerate(zip(v, replacement))
            if b != c for d in (-2, -1, 2)]


def windows(n):
    for i in range(n):
        t, j = 65*i, east(n)-27*i
        yield t+1, j-1, 1
        yield t+2, j-1, 1
        yield t+3, j-2, 5
        yield t+4, j+2, 1
        yield t+6, j-1, 2
        yield t+13, j-4, 1
        yield t+65, j-20, 1
    yield date(n), place(date(n))-9, 10


@dataclass(frozen=True)
class Replay:
    heads: str
    written: str
    delayed: str
    survivors: str
    commands: str
    contact: str
    alarm: int | None
    end: int
    backend: str


def replay(v, replacement=None, backend="auto"):
    """Read literal probes and check the first site-2 pair of lows through the deadline."""
    n = len(binary(v))
    r = v if replacement is None else replacement
    edits = changes(v, r)
    board = load(v, backend)
    name, cells = sample(board, windows(n), backend, flips=edits)
    _, alarm = first(board, "00", deadline(n), backend, site=2, vertical=True, flips=edits)
    heads, written, delayed, survivors, commands = "", "", "", "", ""
    for i, (a, b) in enumerate(zip(v, r)):
        h, k, raw, again, child, op, register = cells[7*i:7*i+7]
        # orbits.sample returns the pre-edit row. Apply exactly those flips
        # for the simultaneous horizontal word at tick 3.
        assert raw == str(1-int(a))+a+"00"+a
        if a != b:
            raw = bits(int(raw[::-1], 2) ^ 19, 5)
        heads += h+k
        written += raw[3:]
        delayed += raw[3]+again
        if again == "1":
            survivors += child
        commands += op
        assert child == "0"+b
        assert op == register == str(int("1" in r[:i+1]))
    assert heads == "".join(str(1-int(c))+c for c in v)
    assert written == delayed == "".join("0"+c for c in r)
    assert survivors == "01"*r.count("1")
    assert cells[-1] == PIN_KEY+str(int(not survivors))
    assert alarm == (None if survivors else deadline(n))
    return Replay(heads, written, delayed, survivors, commands, cells[-1], alarm, deadline(n), name)


def early(board, periods=2):
    """Directly run the ten rightmost nontrivial rays for 256 ticks per visit."""
    if periods < 1:
        raise ValueError("positive visit count required")
    z = int(board.data[-10:][::-1], 2)
    result = []
    for _ in range(periods):
        for t in range(256):
            if t == 3:
                result.append(bits(z & 3, 2))
            z = step(z)
    return result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="00101")
    p.add_argument("--rewrite", help="optional diagnostic replacement word of equal length")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    out = replay(args.bits, args.rewrite, args.backend)
    print(out)
    print(f"Full moving return period bound from Lean: 2^{exponent(len(args.bits))}")
    if args.bits and args.rewrite is None:
        print("Direct first-slot reads, 256 ticks apart:", early(load(args.bits, args.backend), 4))


if __name__ == "__main__":
    main()
