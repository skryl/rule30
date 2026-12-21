"""A full physical sign changes in the middle of each signed tally operation."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


TURN = "00011100011101111"
HALF = (TURN+pair.USE, pair.USE+TURN)


class Banks(NamedTuple):
    positive: str
    zero: str

    def pairs(self):
        if len(binary(self.positive)) != len(binary(self.zero)):
            raise ValueError("bank lengths differ")
        return tuple(zip(self.positive, self.zero))

    def lines(self):
        return "".join(HALF[int(bit)] for command in self.pairs() for bit in command)


def board(bits, groups):
    """One passive word per sign, then two passive half-commands per bit pair."""
    row = counter.board(bits)
    offset = 23+5*len(bits)
    fields = []
    for sign, operands in groups:
        if sign not in (0, 1):
            raise ValueError("expected a binary sign")
        code = pair.ENTRY[sign]+operands.lines()+pair.RELEASE
        fields.append(pair.field(code, offset % 29))
        offset += code.count("0")
    patch = "".join(reversed(fields))
    return Row(patch+row.data, row.start-len(patch), row.left, row.right)


def schedule(windows, n, t, bound, width=17):
    choices = []
    for k in range(bound+1):
        start = t+29*k
        keys = [(u, u+1-n, 2) for u in range(start, start+width)]
        windows.update(keys)
        choices.append(keys)
    return choices


def read(raw, choices, released=False):
    for k, keys in enumerate(choices):
        if raw[keys[0]] == "00":
            continue
        code = "".join("2" if raw[key][0] == "1" else raw[key][1] for key in keys)
        bit = int(code[0] == "1")
        if not code.startswith("2121" if released else pair.MARK[bit]):
            raise AssertionError((keys[0], code))
        return pair.Signal(k, bit)
    raise AssertionError("no departure in the permitted range")


def observe(bits, groups, backend="auto"):
    """Read every sign and lag. Completed commands use one tick reference per size."""
    groups = tuple(groups)
    row = board(bits, groups)
    windows = set()
    visits = []
    n, t, k = counter.port(len(bits)), 6+488*len(bits), len(bits)
    reference = 0
    for _, operands in groups:
        length = len(operands.positive)
        for i in range(2*length+1):
            options = schedule(windows, n+328+1244*i, t+230+917*i, k+i)
            visits.append((options, reference+i//2))
        t += 374+1834*length
        n += 527+2488*length
        k += 2*length
        reference += length
    final = schedule(windows, n, t, k, 4)
    windows = sorted(windows)
    engine, raw = sample(row, windows, backend)
    raw = dict(zip(windows, raw))
    pairs = []
    for options, bias in visits:
        count, sign = read(raw, options)
        pairs.append(pair.Signal(count-bias, sign))
    return engine, pairs, read(raw, final, True).count-reference


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("groups", nargs="+", help="sign,x,y with equal-length bit strings x and y")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    groups = []
    for arg in args.groups:
        sign, x, y = arg.split(",")
        groups.append((int(sign), Banks(x, y)))
    engine, visits, result = observe(args.bits, groups, args.backend)
    print(engine, *visits)
    print("signed tally", result)


if __name__ == "__main__":
    main()
