"""Exhaustion, ordered mismatch records, and their continued growth in Bobbin."""
from argparse import ArgumentParser

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.general.rule30.rule30 import binary


def block(a, b):
    return '0'+a+4*b+5*a+b+4*a+'0000'


def code(left, right):
    if len(binary(left)) != len(binary(right)):
        raise ValueError("the input words must have equal lengths")
    return ''.join(block(a, b) for a, b in zip(left, right))+'000'


def load(left, right):
    return ''.join((X, Y)[int(b)] for b in code(left, right))+'0'


def pass_once(t, tape):
    """Pop all old symbols. Absolute command t chooses the next table entry."""
    word = ''.join(TABLE[(t+j) % 5] for j, b in enumerate(tape) if b == '1')
    return t+len(tape), word


def residues(t, tape):
    return tuple((t+i) % 5 for i, b in enumerate(tape) if b == '1')


def lanes(left, right, m):
    if m < 0:
        raise ValueError("expected nonnegative growth index")
    blocks = {'00': (), '11': (), '01': ((1,)*(m+1)+(2,))*5, '10': (1,)*5}
    return tuple(x for a, b in zip(left, right) for x in blocks[a+b])


def candidate(left, right):
    letters = code(left, right)
    return 11*len(letters)+1+5*letters.count('1')


def verify(left, right, cycles=3):
    t, tape = 0, load(left, right)
    for _ in range(3):
        if not tape:
            raise AssertionError("early exhaustion")
        t, tape = pass_once(t, tape)
    for m in range(cycles+1):
        if (t+len(tape)) % 5 != 4 or residues(t, tape) != lanes(left, right, m):
            raise AssertionError("lost a mismatch record")
        if left == right:
            if t+len(tape) != candidate(left, right) or any(b == '1' for b in tape):
                raise AssertionError("wrong exhaustion date")
            return t+len(tape)
        if not tape:
            raise AssertionError("lost the surviving tape")
        for _ in range(3):
            t, tape = pass_once(t, tape)
    return None


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("left")
    ap.add_argument("right")
    args = ap.parse_args()
    print("X/Y", code(args.left, args.right).translate(str.maketrans("01", "XY")))
    print("third-generation residues", lanes(args.left, args.right, 0))
    print("first empty command", verify(args.left, args.right))
