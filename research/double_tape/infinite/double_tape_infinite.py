#!/usr/bin/env python3
"""One finite input serves every observation depth of the borrow chain."""
from argparse import ArgumentParser
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.cascade.double_tape_cascade import aim, digits, scan, word
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

PRE = 14
CYCLE = 254
BLOCKS = PRE+CYCLE+1


@cache
def ether():
    """Generate the 269 blocks of the Lean certificate, highest ray first."""
    xs = [word(0)]
    for _ in range(BLOCKS-1):
        xs.append(aim(xs[-1], 16, xs[-1], 8))
    assert xs[-1] == xs[PRE]
    return tuple(xs)


def block(i):
    return ether()[i if i < PRE else PRE+(i-PRE) % CYCLE]


def key():
    return int("".join(f"{w:016b}" for w in ether()), 2)


@cache
def inverse(upper, target):
    return aim(target, 16, upper, 8)


def patch(b):
    """Compile a finite deviation from the repeating profile.

    Each inverse uses 16 bits of context. Once the context agrees
    with the zero profile beyond the old patch, all later blocks
    agree by the same recurrence.
    """
    ds = digits(b)
    changed = []
    for i, d in enumerate(reversed(ds), 1):
        top = word(d)
        result = [top]
        for j in range(BLOCKS+CYCLE*i-1):
            if j >= len(changed) and top == block(j):
                break
            target = changed[j] if j < len(changed) else block(j)
            top = inverse(top, target)
            result.append(top)
        else:
            raise AssertionError("inverse did not synchronize in the certified overlap")
        changed = result
    return changed


def infinite(b, q):
    """The exact row of Cascade.infinite. There is no depth parameter."""
    _natural(b, q)
    if q > 1:
        raise ValueError("one trigger bit is required")
    xs = patch(b)
    n = BLOCKS+CYCLE*len(digits(b))
    xs.extend(block(i) for i in range(len(xs), n))
    data = "".join(f"{w:016b}"[::-1] for w in reversed(xs))+str(q)+"1"
    left = "".join(f"{block(n+i):016b}" for i in range(CYCLE))
    return Row(data, start=-16*n, left=left, right="0")


def replay(x, depth, *, force=None):
    """Read any finite number of stages on a previously compiled row."""
    _natural(depth)
    return scan(packed(cone(x, -16*depth, 7)), depth, force=force)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int)
    parser.add_argument("--hold", action="store_true")
    parser.add_argument("--depth", type=int, nargs="+", default=[16, 128, 1024])
    args = parser.parse_args()
    row = infinite(args.b, int(not args.hold))
    for k in args.depth:
        s = replay(row, k)
        print(f"k={k} opening={s.before} closing={s.after} terminal={s.signals[-1]}")
