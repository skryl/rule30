"""Raw unshifted binary INC and DEC, chained by a live zero bit."""
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.renew_compare.two_renew_compare import program

ROTATE = 140453


def issue(n, k):
    """k is the number of high operand bits. One last fixed zero captures overflow."""
    if k < 0 or not 0 <= n < 2**(k+1):
        raise ValueError("operand does not fit")
    yield 120128 + ((n & 1) << 18)
    yield ROTATE
    yield ROTATE
    for i in range(1, k+2):
        yield 165245 + (((n >> i) & 1) << 18)
        yield from (ROTATE, 131331, ROTATE, ROTATE, ROTATE, ROTATE)


@dataclass(frozen=True)
class Bank:
    start: int
    k: int

    @property
    def end(self):
        return self.start+3+7*(self.k+1)

    def turn(self, i):
        return self.start if i == 0 else self.start+3+7*(i-1)


@dataclass(frozen=True)
class Board:
    row: Row
    origin: int
    y: Bank
    x: Bank

    @property
    def date(self):
        return 13*(self.origin//6)+4

    def address(self, name, i, kind="write"):
        bank = {"X": self.x, "Y": self.y}.get(name)
        if bank is None or i not in range(bank.k+1):
            raise ValueError("expected X or Y and a digit of that operand")
        t = bank.turn(i)
        if kind == "input":
            return 13*t, self.origin-6*t-1
        if kind != "write" or i == 0:
            raise ValueError("expected input or a high written digit")
        return 13*t+4, self.origin-6*t+1


def install(a, b, phase_x, phase_y, x, y, *, k=None, l=None, backend="auto"):
    """No outcomes, carries or zero flags enter the assembler."""
    drive = program(a, b, phase_x, phase_y)
    first = Bank(len(drive), (y//2).bit_length() if k is None else k)
    second = Bank(first.end+2, (x//2).bit_length() if l is None else l)
    word = (drive+tuple(issue(y, first.k))+(18630, ROTATE)
            +tuple(issue(x, second.k))+(26522, ROTATE)+SEAL+(280326,)*41)
    if len(word) != second.end+108:
        raise AssertionError("unexpected program cost")
    n = len(word)
    pad = 8*((7*n+47)//48)
    while True:
        tape = compact(word, pad, 1, backend)
        if tape is not None:
            row = Row(tape+f"{PACKETS[4]:08b}"[::-1], -66*(n+pad), "10")
            return Board(row, 6*(n+pad), first, second)
        if pad >= 2048*n:
            raise AssertionError("the uniform guard failed")
        pad = min(2048*n, 2*pad)


class Update(NamedTuple):
    debit: int
    before: int
    early: int
    written: int
    underflow: int
    zero: int
    value: int


class Trace(NamedTuple):
    y: Update
    x: Update
    hits: tuple[int, ...]


def replay(board, *, flip=None):
    """Observe both updates in one cone. The edit is (bank, bit, kind).

    For high bits early records the write at +3, written at +4.
    Only the +4 bit can be edited. The arithmetic guarantee for a
    written-bit edit requires an odd debit or even increment.
    """
    selected = None if flip is None else board.address(*flip)
    end = board.date+23
    lo = -64-end
    z = int(cone(board.row, lo, board.origin+8+end)[::-1], 2)
    commands, taps, done = {}, {}, {}
    for bank in board.y, board.x:
        commands[13*bank.start] = board.origin-6*bank.start
        done[13*bank.end] = board.origin-6*bank.end
        for i in range(bank.k+2):
            t, j = 13*bank.turn(i), board.origin-6*bank.turn(i)
            taps[t] = i, j-1, "input"
            if i:
                taps[t+3] = i, j+2, "early"
            taps[t+4] = i, j+(1 if i else 3), "written"
    updates, hits = [], []
    for t in range(end+1):
        base = lo+t
        if selected is not None and t == selected[0]:
            z ^= 1 << (selected[1]-base)
        if t in commands:
            debit = (z >> (commands[t]-base+7)) & 1
            words = {"input": 0, "early": 0, "written": 0}
        if t in taps:
            i, j, key = taps[t]
            bit = (z >> (j-base)) & 1
            words[key] |= bit << i
            if not i and key == "written":
                words["early"] |= bit
        if t in done:
            packet = (z >> (done[t]-base)) & 255
            if packet not in (PACKETS[0], PACKETS[3], PACKETS[4]):
                raise AssertionError(f"unrecognized final packet {packet}")
            underflow = (packet >> 2) & 1
            zero = 1-((packet >> 7) & 1)
            value = 0 if underflow else words["written"]
            updates.append(Update(debit, words["input"], words["early"],
                                  words["written"], underflow, zero, value))
        if (z >> (-64-base)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(*updates, tuple(hits))


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    for param in ("a", "b", "phase_x", "phase_y", "x", "y"):
        parser.add_argument(param, type=int)
    parser.add_argument("--k", type=int)
    parser.add_argument("--l", type=int)
    parser.add_argument("--flip", nargs=3, metavar=("BANK", "BIT", "KIND"))
    args = parser.parse_args()
    board = install(args.a, args.b, args.phase_x, args.phase_y,
                    args.x, args.y, k=args.k, l=args.l)
    edit = None
    if args.flip:
        name, i, kind = args.flip
        edit = name, int(i), kind
        print("Flip at tick and physical site", board.address(*edit))
    print(replay(board, flip=edit))
    print("Possible detector date", board.date)
