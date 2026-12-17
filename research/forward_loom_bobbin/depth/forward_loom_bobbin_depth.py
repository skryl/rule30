"""Compare two depths by actual exhaustion in the Bobbin tag source."""
from argparse import ArgumentParser

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load, scan, send


def tree(i):
    """The four initial symbols each acquire five descendants per level."""
    if i < 0:
        raise ValueError("negative depth")
    w = '3333'
    for _ in range(i):
        w = w.replace('3', '333033')
    return w


def blocks(w):
    return ''.join({'0': P, '3': B}[r] for r in w)


def tags(w):
    return ''.join({'0': '000100', '3': '010000'}[r] for r in w)


def pair(i, j, xy=True):
    w = tree(i)+tree(j)
    return load(tags(w)+'0000') if xy else blocks(w)


def compare(i, j):
    """Reach an empty list or the invariant q=4 with no residue three."""
    s = State(0, tuple(map(int, tree(i)+tree(j))))
    for _ in range(min(i, j)+3):
        if not s.ones:
            return True
        if s.write == 4 and 3 not in s.ones:
            return False
        s = send(*s)
    raise AssertionError("no certificate within two sweeps of first completion")


def literal(tape, n):
    """Replay consecutive raw sweeps, grouping each row's appends in order."""
    from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE

    t = 0
    for _ in range(n+1):
        yield t, tape, scan(t, tape)
        if not tape:
            return
        new = ''.join(TABLE[(t+i) % 5] for i, b in enumerate(tape) if b == '1')
        t += len(tape)
        tape = new


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", type=int)
    parser.add_argument("right", type=int)
    parser.add_argument("--blocks", action="store_true", help="use P and B directly")
    args = parser.parse_args()
    i, j = args.left, args.right
    expected = compare(i, j)
    for t, w, (q, ones) in literal(pair(i, j, not args.blocks), min(i, j)+6):
        print(f't={t} length={len(w)} q={q} ones={len(ones)} front={ones[:12]}')
        if not w or (q == 4 and ones and 3 not in ones):
            if (not w) != expected:
                raise AssertionError("conflicting source and FIFO outcomes")
            print('empty' if expected else 'permanently nonempty')
            return
    raise AssertionError("incomplete comparison")


if __name__ == '__main__':
    main()
