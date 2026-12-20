"""Two-sweep control words for the original five-rule Bobbin FIFO."""

from argparse import ArgumentParser
from functools import cache

from research.bobbin.logic_return.bobbin_logic_return import SLOTS, sweep
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import PUT


def advance(sig, r):
    """Append digit r to a word of action (p,q) -> (p+d,q+f[p])."""
    d, *f = sig
    for offset in PUT[r]:
        # This child becomes a 3 precisely for one initial cursor.
        p = (3-d-offset) % 5
        f[p] = (f[p]+1) % 5
    return ((d+(r == 3)) % 5, *f)


def signature(word):
    sig = (0,)*6
    if set(word) - set('01234'):
        raise ValueError("expected digits 0 through 4")
    for r in word:
        sig = advance(sig, int(r))
    return sig


@cache
def shortest():
    """BFS from the empty word. Each edge appends one letter."""
    queue = [(0,)*6]
    words = {queue[0]: ''}
    for sig in queue:
        for r in range(5):
            child = advance(sig, r)
            if child not in words:
                queue.append(child)
                words[child] = words[sig]+str(r)
    return words


def program(d, f):
    """Direct 29-letter upper bound used in the Lean proof."""
    return ''.join('0'*f[i]+'3' for i in (3, 2, 1, 0, 4))+'3'*d


def middle(l, r, d, g, *, direct=False):
    """Choose w once so the cursor of l+w+r visits p, p+d, g[p]."""
    if len(g) != 5 or any(i not in range(5) for i in (d, *g)):
        raise ValueError("expected a shift and five targets modulo five")
    a, *left = signature(l)
    b, *right = signature(r)
    t = (d-a-b) % 5
    f = [0]*5
    for p in range(5):
        i = (p+a) % 5
        f[i] = (g[p]-p-d-left[p]-right[(i+t) % 5]) % 5
    return program(t, f) if direct else shortest()[(t, *f)]


def literal(word, p):
    return ''.join(SLOTS[int(i)] for i in word)+'0'*p


def trace(word, p):
    """Actual binary appendant sweeps, including the initial cursor."""
    tape = literal(word, p)
    t, tape = sweep(0, tape)
    u, tail = sweep(t, tape)
    return t % 5, u % 5, (u+len(tail)) % 5


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--left', default='')
    parser.add_argument('--right', default='')
    parser.add_argument('--shift', type=int, default=0)
    parser.add_argument('--target', default='10000')
    parser.add_argument('--direct', action='store_true')
    args = parser.parse_args()
    g = tuple(map(int, args.target))
    w = middle(args.left, args.right, args.shift, g, direct=args.direct)
    z = args.left+w+args.right
    print(f"Word {args.left}[{w}]{args.right}")
    for p in range(5):
        phases = trace(z, p)
        print(' → '.join(map(str, phases)))
        assert phases == (p, (p+args.shift) % 5, g[p])


if __name__ == '__main__':
    main()
