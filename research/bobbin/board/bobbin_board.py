"""Exact source replay and symbolic Rule 30 dates for the phase-two receiver."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.lace.bobbin_lace import X, Y, pass_once, residues
from research.bobbin.lace_mark.bobbin_lace_mark import advance, date, half
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Schedule:
    pairs: int
    index: int
    width: int
    offset: int

    def __post_init__(self):
        if min(self.pairs, self.width, self.offset) < 0 or self.index < 62*self.pairs+17:
            raise ValueError("invalid comparison geometry")

    @property
    def unit(self):
        return 1 << (self.index+16)

    @property
    def release(self):
        return self.unit*(1+4*((1 << self.width)+1+self.offset))

    @property
    def opening(self):
        return self.release-(33*self.pairs+10)

    @property
    def trigger(self):
        return self.release+4*self.unit+2

    @property
    def due(self):
        return self.trigger+72+129*(self.trigger+1)

    @property
    def rightmost(self):
        return 40*self.trigger+8*self.unit+62*self.pairs+111

    @property
    def horizon(self):
        multiplier = 26*(9+4*((1 << self.width)+self.offset))
        return self.index+multiplier.bit_length()-1

    def minimum(self, end):
        """Smallest offset that lets an empty launch precede the report."""
        if end < 0:
            raise ValueError("negative command")
        required = 1 << max(0, end-self.index)
        return max(0, (required+103-(234+104*(1 << self.width))) // 104)

    def early_positive(self, tape):
        """Decide the positive witness on a matched tape at the selected command.

        The sender has to start within this command. The preceding source
        history, including reachability, remains the caller's responsibility.
        """
        if not binary(tape).startswith("1") or len(tape) > self.width:
            raise ValueError("expected a high head within the width bound")
        t = self.index+1
        post = advance(self.index, tape, 1)
        if date(t, post) <= self.trigger:
            raise ValueError("sender starts after selected command")
        highs = residues(t, post)
        return all(r == 3 for r in highs) and self.minimum(t+len(post)+len(highs)) <= self.offset


def code(left, right):
    if len(binary(left)) != len(binary(right)):
        raise ValueError("expected equal-length operands")
    fields = "".join(half(a, b)+half(b, a) for a, b in zip(left, right))
    return fields+"011100001110001000"+"1"*(20*len(left))+"0000101100"


def load(left, right):
    return "".join((X, Y)[int(b)] for b in code(left, right))+"0"


def schedule(n):
    if n < 0:
        raise ValueError("negative pair count")
    return Schedule(n, 1300*n+367, 40*n+15, 1 << (40*n+13))


def verify(left, right, cycles=3):
    """Check the individual pop/write trace against the independent sweep model."""
    if cycles < 0:
        raise ValueError("negative cycle count")
    w = load(left, right)
    n = len(left)
    s = schedule(n)
    m = sum(a != b for a, b in zip(left, right))
    j = s.index
    tape = advance(0, w, j)
    if len(w) >= j or len(tape) != s.width+5*(m > 0)-5*m or tape[0] != str(int(m == 0)):
        raise AssertionError("wrong generated decision")
    if not date(j, tape) < s.opening < s.trigger:
        raise AssertionError("early opening")
    post = advance(j, tape, 1)
    if post != tape[1:]+(X if m == 0 else ""):
        raise AssertionError("wrong decision write")
    t, raw = 0, w
    for _ in range(5):
        t, raw = pass_once(t, raw)
    if t != 1340*n+388-5*m or raw != advance(j, tape, t-j):
        raise AssertionError("wrong fifth sweep")
    if m == 0:
        if not s.early_positive(tape) or s.horizon != t+1 or raw != "0":
            raise AssertionError("wrong positive branch")
        returned = advance(j+1, post, s.width-1)
        if returned != X+"0" or advance(j+s.width, returned, 1) != "10000":
            raise AssertionError("X did not return")
        if not (s.trigger+72 < date(j+1, post) < date(j+s.width+1, "10000")
                < date(t+1, "") < s.due):
            raise AssertionError("wrong response dates")
        return t+1
    for r in range(cycles+1):
        block = (1,)*r+(0,)+(1,)*r+(4,)
        if residues(t, raw) != block*(5*m):
            raise AssertionError(("wrong growth", r))
        for _ in range(3):
            t, raw = pass_once(t, raw)
    return None


def switch(bit):
    """The first source cell is the only change between these sharp examples."""
    if bit not in ("0", "1"):
        raise ValueError("expected one bit")
    fixed = {3, 8, 9, 13, 16, 21, 26, 28, 33, 38, 43, 48}
    return bit+"".join(str(int(i in fixed)) for i in range(1, 73))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    args = parser.parse_args()
    end = verify(args.left, args.right)
    board = schedule(len(args.left))
    print("phase-two command", board.index)
    print("first empty command", end)
    print("report date bit length", board.due.bit_length() if end else None)
