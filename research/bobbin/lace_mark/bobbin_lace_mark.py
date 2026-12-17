"""A Bobbin comparison with a true write on equality and growing errors."""
from argparse import ArgumentParser
from collections import deque

from research.bobbin.lace.bobbin_lace import TABLE, X, Y, pass_once, residues
from research.queue_veto.compare.queue_veto_compare import short_check
from research.general.rule30.rule30 import binary


def half(a, b):
    return ("011100001111"+str(1-int(a))+str(1-int(b))*5
            +"0000"+b*5+a+"0110000")


def code(x, y):
    """Each variable slot uses just one input bit or its complement."""
    if len(binary(x)) != len(binary(y)):
        raise ValueError("expected equal-length inputs")
    tail = "011100001011111"+"1"*(20*len(x))+"000011110110000000"
    return "".join(half(a, b)+half(b, a) for a, b in zip(x, y))+tail


def load(x, y):
    return "".join((X, Y)[int(b)] for b in code(x, y))+"0"


def advance(t, tape, k):
    """Run k individual commands, rejecting any premature empty tape."""
    q = deque(tape)
    for j in range(t, t+k):
        if not q:
            raise AssertionError(("already empty", j))
        if q.popleft() == "1":
            q.extend(TABLE[j % 5])
    return "".join(q)


def command(x, y):
    j = 1300*len(x)+428
    return j, advance(0, load(x, y), j)


def body(tape):
    return (1 << len(tape))-1+(int(tape[::-1], 2) if tape else 0)


def date(t, tape):
    return (2*body(tape)+5) << (16+t)


def schedule(n, k=0):
    unit = 1 << (16+1300*n+428)
    size = 1 << (40*n+31)
    release = unit*(1+4*(size+1+k))
    trigger = release+4*unit+2
    return release-(33*n+10), trigger, trigger+72+129*(trigger+1)


def verify(x, y, cycles=3, k=0):
    n = len(x)
    if cycles < 0 or not 0 <= k < 1 << (20*n+9):
        raise ValueError("invalid cycle count or offset")
    j, tape = command(x, y)
    m = sum(a != b for a, b in zip(x, y))
    opening, trigger, due = schedule(n, k)
    if len(tape) != 40*n+31-5*m+(m != 0) or tape[0] != str(int(m == 0)):
        raise AssertionError("wrong decision tape")
    if not date(j, tape) < opening < trigger:
        raise AssertionError("no room for comparison")
    next_tape = advance(j, tape, 1)
    if next_tape != tape[1:]+("0" if x == y else ""):
        raise AssertionError("wrong append")
    t, w = 0, load(x, y)
    for _ in range(4):
        t, w = pass_once(t, w)
    if advance(j, tape, t-j) != w or t != 1320*n+459-20*m:
        raise AssertionError("individual commands disagree with sweep")
    if m == 0:
        if w != "0"*(20*n+5) or t+len(w) != 1340*n+464:
            raise AssertionError("wrong last sweep")
        if not trigger+72 < date(j+1, next_tape) < date(t+len(w), "") < due:
            raise AssertionError("wrong physical order")
        return t+len(w)
    for r in range(cycles+1):
        if residues(t, w) != ((1,)*(1+r)+(2,))*5*m:
            raise AssertionError(("wrong growing payload", r))
        for _ in range(3):
            t, w = pass_once(t, w)
    return None


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("x")
    ap.add_argument("y")
    ap.add_argument("--short", action="store_true", help="replay with reduced delays")
    args = ap.parse_args()
    i, w = command(args.x, args.y)
    print("command", i, "head", w[0], "length", len(w))
    print("first empty command", verify(args.x, args.y))
    if args.short:
        print("shortened comparison and alarm", *short_check(args.x, args.y))
