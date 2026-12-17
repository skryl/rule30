"""A comparator selects INC or DEC on Y and then tests the written value."""
from dataclasses import dataclass
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import (FINAL, RECEIVER, _back, _bits, _border,
                                _clear, _dense, _digit)
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import PACKETS, DETECTOR
from research.two.five_maps.two_five_maps import codes
from research.two.renew_compare.two_renew_compare import program


@dataclass(frozen=True)
class Station:
    row: Row
    origin: int
    date: int
    turns: int
    width: int

    @property
    def sign(self):
        return 13*self.turns+2, self.origin-6*self.turns+2

    def written(self, i):
        if i not in range(self.width):
            raise ValueError("digit outside the bank")
        t, j = self.sign
        return t+19+26*i, j-15-18*i


def install(a, b, x, y, n, width=None, backend="auto"):
    """n is an independent Y operand, and x,y are the comparator phases."""
    drive = program(a, b, x, y) + tuple(codes((4,)))
    bank = _bank(n, width)
    row, origin, date = _layout(drive, (bank,), backend)
    return Station(row, origin, date, len(drive), bank[1])


def _bank(n, width):
    if width is None:
        width = ((n//2).bit_length()+1)//2
    if width < 0 or not 0 <= n//2 < 4**width:
        raise ValueError("operand does not fit")
    return n, width


def _layout(drive, banks, backend):
    places = sum(k for _, k in banks)
    contact = 13*len(drive)+2+8*len(banks)+26*places
    distance = 6*len(drive)-2+8*len(banks)+18*places
    chunks = (contact+12)//13
    slack = 13*chunks-contact
    turns = chunks+5
    span = turns+len(FINAL)
    drift = distance-6*chunks+slack
    # Start at the same guard length as double_relay_guard._strip.
    pad = 8*((7*span+47)//48)
    while True:
        size = span+pad
        origin = 6*size+drift
        data = ("1" if turns % 2 else "") + "01"*(53*turns//2)
        data += fast(FINAL, pad, 1, backend)
        data = _dense(RECEIVER, data, backend)
        data = _back(data, slack, "0"*slack, backend)+"0"*(2*slack)
        for n, width in reversed(banks):
            for i in reversed(range(width)):
                d = (n//2 >> (2*i)) & 3
                data = _digit(d, _digit(d//2, data, backend), backend)
            gate = 98 if n % 2 else 6126
            data = _back(data, 8, _border(gate, 8), backend)+_bits(gate, 16)
        data = _dense(drive, _back(data, 2, "21", backend), backend)
        if len(data) != 72*size+drift:
            raise AssertionError("wrong installation width")
        if _clear(data, span, origin):
            row = Row(data+_bits(PACKETS[4], 8), -66*size, "10")
            return row, origin, 13*size+4
        if pad >= 2048*span:
            raise AssertionError("guard check failed")
        pad = min(2048*span, 2*pad)


class Trace(NamedTuple):
    debit: int
    before: int
    digits: tuple[int, ...]
    reread: tuple[int, ...]
    zero: int
    value: int
    hits: tuple[int, ...]


def replay(board, *, flip=None):
    """Use flip='sign' for the command or an index for a written high bit."""
    selected = None if flip is None else board.sign if flip == "sign" else board.written(flip)
    return _traces(board, ((board.sign, board.width),), selected)[0]


def _traces(board, banks, selected):
    """Trace consecutive banks in one uninterrupted cone."""
    end = board.date+23
    lo = -64-end
    data = int(cone(board.row, lo, board.origin+8+end)[::-1], 2)
    views, hits = [], []
    (ts, js), width = banks[0]
    for t in range(end+1):
        if selected is not None and t == selected[0]:
            data ^= 1 << (selected[1]-lo-t)
        i, dt = divmod(t-ts-8, 26)
        pos = js-8-18*i-lo-t
        if t == ts+8:
            after = 1-((data >> (pos+4)) & 1)
        if i == width and dt == 0:
            zero = (data >> pos) & 1
            views.append((debit, before, tuple(digits), tuple(reread), zero,
                          0 if zero else after+1))
            if len(views) < len(banks):
                # This very tick supplies the next sign.
                (ts, js), width = banks[len(views)]
                if ts != t or js-lo-t != pos:
                    raise AssertionError("disconnected bank")
                i = -1
        if t == ts:
            digits, reread = [], []
            debit = (data >> (js-lo-t)) & 1
            before = 1-((data >> (js-14-lo-t)) & 1)
        if 0 <= i < width:
            if dt == 0:
                d = 2*((data >> (pos-18)) & 1)+((data >> (pos-13)) & 1)
                before += d << (2*i+1)
            elif dt == 11:
                d = 2*((data >> (pos-7)) & 1)+((data >> (pos-2)) & 1)
                digits.append(d)
                after += d << (2*i+1)
            elif dt == 13:
                reread.append((data >> (pos-9)) & 1)
        if ((data >> (-64-lo-t)) & ((1 << 137)-1)) == DETECTOR:
            hits.append(t)
        data ^= (data >> 1) | (data >> 2)
    return tuple(Trace(*v, tuple(hits)) for v in views)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    for name in ("a", "b", "x", "y", "operand"):
        parser.add_argument(name, type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--flip", help="sign or zero-based digit")
    args = parser.parse_args()
    board = install(args.a, args.b, args.x, args.y, args.operand, args.width)
    flip = args.flip if args.flip in (None, "sign") else int(args.flip)
    print("Possible detector date", board.date)
    print("Sign site and tick", board.sign[1], board.sign[0])
    print(replay(board, flip=flip))
