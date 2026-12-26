"""Deliver three sum bits and the earlier computed command in one row."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_dial as dial
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Reading(NamedTuple):
    engine: str
    gate: int
    command: int
    tick: int
    site: int
    word: str
    sum_bits: str
    next_write: int
    nand: int


def board(bits, p, q):
    """A fixed western operation for each pair, independent of population."""
    if p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected two operands")
    slots = binary(bits)*56
    east = dial.pair.counter.board(slots)
    phase = 23+5*len(slots)
    code = (dial.route.fan.PAD*2+dial.route.fan.FAN[1]
            + "".join(dial.route.GATE[c] for c in (1, p, 1, q, 1, 1))
            + dial.pair.USE*51 + dial.pair.RELEASE + dial.route.fan.PAD*2)
    west = dial.bridge._restore("00000110", 453, "12", False)
    west += f"{dial.checker.CONVERTER:0589b}"
    west = dial.bridge._undo(west, phase+code.count("0"), 6+488*len(slots)+23566, False)
    patch = west+dial.pair.field(code, phase % 29)
    if len(patch) != 33410:
        raise AssertionError("wrong western width")
    return Row(patch+east.data, -33411, "0", east.right)


def observe(bits, p, q, *, backend="auto"):
    x = board(bits, p, q)
    boot = 6+27328*len(bits)
    # Schedule every weight and command independently of the actual input.
    slots = [(boot+4329+1624*i, boot+4329+1624*i-5891, 1)
             for i in range(len(bits)+1)]
    dates = [boot+24023+1624*i+1502*a for i in range(len(bits)+1) for a in (0, 1)]
    keys = sorted(slots+[(t, t-33411, 8) for t in dates]
                  + [(t+1, t-33409, 2) for t in dates])
    engine, cells = sample(x, keys, backend)
    values = dict(zip(keys, cells, strict=True))
    m = bits.count("1")
    a = int(values[slots[m]])
    if a != p & q or any(values[j] != "0" for j in slots[:m]):
        raise AssertionError("wrong AND schedule")
    t = dates[2*m+a]
    word = values[t, t-33411, 8]
    result = word[0]+word[2:4]
    nand, update = map(int, values[t+1, t-33409, 2])
    if int(result, 2) != (m+a) % 8 or int(word[4]) != a:
        raise AssertionError((word, m, a))
    if update != int(result[1]) ^ (int(result[2]) | a):
        raise AssertionError((word, update))
    if nand != int((result[1:] == "10") if a else (result[1:] != "11")):
        raise AssertionError((word, nand))
    return Reading(engine, slots[m][0], a, t, t-33411, word, result, update, nand)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(observe(args.bits, args.p, args.q, backend=args.backend))


if __name__ == "__main__":
    main()
