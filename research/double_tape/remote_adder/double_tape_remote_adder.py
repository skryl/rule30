"""Raw packet addition, comparison and one-site interventions on actual sum bits."""
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import gate
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import CODES, Pass
from research.double_tape.remote.double_tape_remote import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS


def column(x, y):
    """The only data-dependent cells are bit 18 of keys 2 and 6."""
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected two binary operands")
    return gate(1, 1-x)+(426038, 145269+(y << 18), 140453, 140453, 140453)


def block(x, y, width, gap=0):
    """Issue an entire two-word addition with just one remote command."""
    _natural(x, y, width, gap)
    if max(x, y).bit_length() > width:
        raise ValueError("both operands must fit the width")
    tape = tuple(c for i in range(width) for c in column(x >> i & 1, y >> i & 1))
    return Pass(gap, 0, tape)


@dataclass(frozen=True)
class Reading:
    x: int
    y: int
    width: int
    command: int
    carries: tuple[int, ...]
    pivot: int
    raw_sum: int
    output: int

    @property
    def overflow(self):
        return self.carries[-1]


def _inputs(program, station, edit):
    tick, windows, flip = 0, [], None
    for index, p in enumerate(program):
        k = p.distance
        windows.extend(((tick, station, 2), (tick+p.date, station+2+p.site-18, 19)))
        t, pos = tick+k+66, station-30-k
        windows.append((t, pos, 8))
        for i in range(len(p.commands)//10):
            windows.extend(((t+26, pos-13, 1), (t+31, pos-8, 1), (t+65, pos-30, 8),
                            (t+78, pos-37, 1), (t+82, pos-33, 1), (t+130, pos-60, 8)))
            if edit == (index, i):
                flip = t+82, pos-33
            t, pos = t+130, pos-60
        tick += p.period
        windows.append((tick, station, 2))
    if edit is not None and flip is None:
        raise ValueError("choose a valid block and sum bit")
    return windows, flip


def _packet(words):
    return PACKETS.index(packed(next(words)))


def _read(words, p, carry, edit):
    width = len(p.commands)//10
    command = 1-carry
    if next(words) != f"{command}1" or packed(next(words)) != CODES[0]+(command << 18):
        raise AssertionError("wrong command or guard")
    if _packet(words) != 2+command:
        raise AssertionError("wrong input packet")
    carries = [carry]
    x = y = pivot = raw_sum = output = 0
    for i in range(width):
        a = 1-int(next(words))
        half = int(next(words))
        middle = _packet(words)
        b, total = int(next(words)), int(next(words))
        last = _packet(words)
        if p.commands[10*i:10*i+10] != column(a, b):
            raise AssertionError("operand literal changed")
        if middle != 4-2*carry-a or half != a ^ carry or total != half ^ b:
            raise AssertionError("wrong packet or sum write")
        x |= a << i
        y |= b << i
        pivot |= half << i
        raw_sum |= total << i
        output |= (total ^ (i == edit)) << i
        expected = ((a+b+carry) >> 1) ^ (i == edit)
        if last not in (2, 3) or 3-last != expected:
            raise AssertionError("carry does not follow the emitted sum")
        carry = 3-last
        carries.append(carry)
    if next(words) != f"{1-carry}1":
        raise AssertionError("incorrect returned phase")
    return Reading(x, y, width, command, tuple(carries), pivot, raw_sum, output)


def train(blocks, *, carry=0, edit=None, backend="auto"):
    """Load (x, y, width, gap) blocks without computing any sums or carries.

    An optional edit=(block, bit) changes the actual sum site after sampling.
    Both indices start at zero. Return (board, tuple of readings, flip).
    """
    if carry not in (0, 1):
        raise ValueError("expected a binary initial carry")
    program = tuple(block(*data) for data in blocks)
    if not program:
        raise ValueError("expected at least one addition")
    board = patch(program, 1-carry, backend=backend)
    windows, flip = _inputs(program, board.station, edit)
    words = iter(sample(board.row, windows, backend, flip=flip)[1])
    rows = []
    for j, p in enumerate(program):
        selected = edit[1] if edit is not None and edit[0] == j else None
        rows.append(_read(words, p, carry, selected))
        carry = rows[-1].overflow
    return board, tuple(rows), flip


def add(x, y, *, width=None, gap=0, carry=0, edit=None, backend="auto"):
    """Add two unsigned words and a carry, optionally flipping one sum cell."""
    _natural(x, y)
    if width is None:
        width = max(1, x.bit_length(), y.bit_length())
    change = None if edit is None else (0, edit)
    p, (row,), flip = train([(x, y, width, gap)], carry=carry, edit=change, backend=backend)
    return p, row, flip


def difference(x, y, *, width=None, gap=0, strict=False, edit=None, backend="auto"):
    """Compute X−Y modulo 2^width. Overflow means X≥Y.

    strict=True computes X−Y−1 and tests X>Y. The measured Y literal
    is the complemented operand installed in the physical adder.
    """
    _natural(x, y)
    if width is None:
        width = max(1, x.bit_length(), y.bit_length())
    _natural(width)
    if y.bit_length() > width:
        raise ValueError("the subtrahend must fit the width")
    return add(x, ((1 << width)-1) ^ y, width=width, gap=gap, carry=int(not strict),
               edit=edit, backend=backend)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--gap", type=int, default=0)
    parser.add_argument("--subtract", action="store_true")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--scan", action="store_true", help="scan through possible first arrival")
    args = parser.parse_args()
    p, r, site = (difference if args.subtract else add)(
        args.x, args.y, width=args.width, gap=args.gap, edit=args.edit)
    print(r)
    print("single edit", site, "overflow", p.result(flip=site), "possible first arrival", p.date)
    if args.scan:
        print("first through arrival", p.first(flip=site))
