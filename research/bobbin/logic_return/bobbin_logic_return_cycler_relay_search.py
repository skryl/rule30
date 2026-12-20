"""Find a reusable increment and a fixed alternative at common phases.

The search uses the anchor expansion with an optional one-zero overhang
at the right end. A positive witness is checked by direct composition.
Only six sweeps and the chosen piece limit are explored.
"""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import product

from .bobbin_logic_return_anchor import Piece, cross, expand, graph, pieces, routes, show
from .bobbin_logic_return_cycler_relay import block


def growing_edges(cap):
    for h in product(range(5), repeat=6):
        for d in range(5):
            t, emitted = cross(h, d)
            for j, x in enumerate(emitted):
                if x != d:
                    continue
                for end, right in expand(t, emitted[j+1:], cap-1, pending=(0,)):
                    # The remaining zero has to preserve this entire history.
                    # Once it does, extending it would just move the register cut.
                    if cross(end, 0) != (end, (0,)):
                        continue
                    left = next(expand(h, emitted[:j][::-1], cap-1-len(right), True), None)
                    if left is not None:
                        start, tail = left
                        yield Piece(start, tail+(d,)+right, end)
                    break


def candidates(cap=150):
    fixed = graph(pieces(6, cap))
    reverse = defaultdict(dict)
    for p, edges in fixed.items():
        for q, w in edges.items():
            reverse[q][p] = w[::-1]
    for middle, emit, register in growing_edges(cap):
        ends = routes(register, fixed)
        for p, west in routes(middle, reverse).items():
            # Inactive layout keeps the data at the very front.
            if cross(p, 0) != (p, (0,)):
                continue
            idle = routes(p, fixed)
            for q in sorted(ends.keys() & idle.keys()):
                first = show(west[::-1]+emit)
                last = show(ends[q])
                still = show(idle[q])
                if block(show(p), first) != (show(register), first+'0'):
                    raise AssertionError('left return')
                if block(show(register), last) != (show(q), last):
                    raise AssertionError('right return')
                if block(show(p), still) != (show(q), still):
                    raise AssertionError('idle return')
                yield show(p), show(q), first, last, still


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cap', type=int, default=150)
    args = parser.parse_args()
    for p, q, left, right, still in candidates(args.cap):
        print(p, q, left, right, still)


if __name__ == '__main__':
    main()
