"""Single normalized front check for the 244-sweep Bobbin cycle."""
from argparse import ArgumentParser
from itertools import product

from .bobbin_logic_return_cycler_twin import ROOT, Op, block, paths

STAIR = "02413" * 5


def core(active, phase, word):
    """Return the phase and reversed prefix after trimming the population."""
    for i, x in enumerate(reversed(word)):
        p = (phase - 2*active) % 5
        if int(x) != (p+1) % 5:
            return phase, word[::-1][i:]
        phase = p
    return phase, ""


def head(signal, r):
    source, target = paths(True, r, Op(625, 25*r+1, signal))[0]
    return source[1:]+"4", target[1:]+"4"


def take(s):
    source, target = paths(False, s, Op(1, 0, False))[0]
    return source[1:], target[1:]


def folded(f, signal, r, s):
    """One necessary head→take→head return. The front f is already normalized."""
    incoming, outgoing = head(signal, r)
    q, g = block(incoming, f)
    if q != outgoing:
        return False
    incoming, outgoing = take(s)
    q, v = block(incoming+"4", g)
    return q[:-1] == outgoing and core(True, int(q[-1]), v) == core(True, 4, f)


def six(f, signal=True):
    return all(folded(f, signal, r, s) for r, s in product(range(3), range(2)))


def reduce_front(f):
    _, rev = core(True, 4, f)
    return rev[::-1]+STAIR[len(STAIR)-(len(f)-len(rev)) % 25:]


def constraints():
    """The two lane pairs that every certificate must satisfy at the stopped state."""
    for name, lanes in (("stopped", (head(True, 0), head(True, 2))), ("take", (take(0), take(1)))):
        ins, outs = [], []
        for source, target in lanes:
            q, _ = block(source, ROOT)
            ins.append("0"+q)
            outs.append("0"+target)
        yield " ".join((name, *ins, *outs))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("front", nargs="?", help="normalized high labels")
    parser.add_argument("--live", action="store_true")
    a = parser.parse_args()
    if a.front is None:
        print(*constraints(), sep="\n")
        return
    if any(x not in "01234" for x in a.front):
        parser.error("expected a sequence of digits 0 through 4")
    f = reduce_front(a.front)
    print("Reduced front", f)
    print("Passes all six necessary tests", six(f, not a.live))


if __name__ == "__main__":
    main()
