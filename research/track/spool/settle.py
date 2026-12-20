"""Decide exhaustion for Weave words with payload (01)^d.

A turn is two literal CTS generations. Positive runs represent either
1s or 01 pairs. Negative runs count individual zeros. Keeping both
counts in binary also makes long homogeneous blocks cheap.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import groupby

from research.track.spool.track_spool import X, Y


def _push(out, n):
    if not n:
        return
    if out and (out[-1] > 0) == (n > 0):
        out[-1] += n
    else:
        out.append(n)


@dataclass(frozen=True)
class Tape:
    paired: bool
    high: bool
    runs: tuple[int, ...]

    @classmethod
    def start(cls, word, phase=4):
        if phase not in (0, 4) or any(c not in "01" for c in word):
            raise ValueError("Expected binary Weave letters and phase 0 or 4")
        return cls(False, phase == 4, tuple((1 if c == "1" else -1) * len(list(g))
                                           for c, g in groupby(word)))

    @property
    def phase(self):
        return 4 if self.high else 0

    @property
    def pure(self):
        return self.high and self.paired and len(self.runs) == 1 and self.runs[0] > 0

    def expand(self):
        """Only for small examples. No expansion is needed for the test."""
        unit = "01" if self.paired else "1"
        return "".join(unit*n if n > 0 else "0"*(-n) for n in self.runs)

    def turn(self, d):
        scale = d if self.high else 1
        q = self.high
        out = []
        for n in self.runs:
            if self.paired and n > 0:
                _push(out, scale*n if q else -n)
                continue
            size = abs(n)
            selected = (size + (not q)) // 2
            _push(out, selected*scale if n > 0 else -selected)
            q ^= bool(size % 2)
        return Tape(self.high, q, tuple(out))


def trace(word, phase=4, d=2):
    if d < 0:
        raise ValueError("The payload multiplicity must be nonnegative")
    tape = Tape.start(word, phase)
    while True:
        yield tape
        if not tape.runs or (d and tape.pure):
            return
        tape = tape.turn(d)


def decide(word, phase=4, d=2):
    """Return (halts, turn of classification, final number of pairs)."""
    for turn, tape in enumerate(trace(word, phase, d)):
        pass
    return not tape.runs, turn, tape.runs[0] if tape.runs else 0


def literal(letters, phase, d):
    """Independent reference interpreter, two complete CTS passes."""
    rules = (Y[0]+"0000", Y[1]+"0000", *X, Y[0]+"0000",
             (Y[0]+Y[1])*d+"0000", "", "")
    tape = "".join(X[int(c)] for c in letters)
    for _ in range(2):
        out = []
        for c in tape:
            if c == "1":
                out.append(rules[phase])
            phase = (phase+1) % 8
        tape = "".join(out)
    return phase, tape


def check(tape, d):
    phase, raw = literal(tape.expand(), tape.phase, d)
    result = tape.turn(d)
    if (result.phase, "".join(X[int(c)] for c in result.expand())) != (phase, raw):
        raise AssertionError((tape, d, phase, raw))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="source letters, before the eight-bit encoding")
    parser.add_argument("-p", "--phase", choices=(0, 4), type=int, default=4)
    parser.add_argument("-d", type=int, default=2, help="number of 01 pairs in the payload")
    parser.add_argument("--check", action="store_true", help="expand and compare literal CTS passes")
    args = parser.parse_args()
    for turn, tape in enumerate(trace(args.word, args.phase, args.d)):
        if args.check:
            check(tape, args.d)
        mode = "pairs" if tape.paired else "plain"
        print(f"turn {turn:3}   phase {tape.phase}   {mode}   {tape.runs}")
    if tape.runs:
        print(f"Continues forever. After k further turns there are {tape.runs[0]} * {args.d}^k pairs.")
    else:
        print("Halts.")


if __name__ == "__main__":
    main()
