"""Locate actual writes changed by a literal input or a single earlier digit."""
import argparse
from dataclasses import dataclass

from research.general.counter.fanout import advance, Code


def tap(level, sites=512, search=8192, seed=1):
    """Find a difference surviving from the start through the end of a half-period."""
    if level < 0 or sites <= 0 or search <= 0:
        raise ValueError("invalid search parameters")
    period = 1 << level
    mask = (1 << sites)-1
    x = y = seed & mask
    for _ in range(period):
        y = advance(y, mask)
    prev, count = None, 0
    for t in range(search):
        d = x ^ y
        if not d:
            break
        j = (d & -d).bit_length()-1
        count = count+1 if j == prev else 1
        if count > period:
            return j
        prev = j
        x, y = advance(x, mask), advance(y, mask)
    raise ValueError("target exceeds the search, increase sites or search time")


@dataclass(frozen=True)
class Write:
    tick: int
    ray: int
    old: int
    left: int
    right: int

    @property
    def site(self):
        return self.ray-self.tick


def load(word):
    """Add a common rightmost one to the finite counter code."""
    if not word or len(word) > 3 or set(word)-{"0", "1"}:
        raise ValueError("short replay expects one to three binary digits")
    clocks = [{"site": tap(i), "tick": (tap(i)-1)*(1 << i)} for i in range(len(word))]
    code = Code(clocks)
    return code.seeds[word] | (1 << code.width)


def digit(x, y, level, periods=4):
    """Compare each run at its own actual target. Each row of the
    result gives the input tick and the two complete gate triples.
    """
    if not 1 <= level <= 3 or periods <= 0:
        raise ValueError("short replay expects levels one to three and positive periods")
    j, k = tap(level, seed=x), tap(level, seed=y)
    mask = (1 << (1+max(j, k)))-1
    p = 1 << level
    start = (max(j, k)-1)*p
    for t in range(start+periods*p):
        if t >= start:
            a, b = (x >> (j-2)) & 7, (y >> (k-2)) & 7
            if a & 2 or b & 2:
                raise AssertionError("the middle cells should be low")
            yield t, a, b
        x, y = advance(x, mask), advance(y, mask)


def run(level, blocks=1, edit=None):
    """The moving frame is closed on the left. No observer supplies bits."""
    if not 2 <= level <= 3 or blocks < 1:
        raise ValueError("the short replay displays levels 2 and 3")
    if edit is not None and not 0 <= edit < level:
        raise ValueError("choose a lower digit")
    j = tap(level)
    base = 8 if edit is None else tap(edit)
    start = 0 if edit is None else (base-1)*(1 << edit)
    first = start+(j-1)*(1 << level)
    bound = 8*max(j-2-base, (1 << level)+1)
    mask = (1 << (j+1))-1
    x, y = 1, 9
    for t in range(first+blocks*bound):
        if edit is not None and t == start:
            y = x ^ (1 << base)
        u, v = advance(x, mask), advance(y, mask)
        if t >= first:
            if not ((x ^ y) >> base) & 1:
                raise AssertionError("lower discrepancy lost")
            for i in range(j-2, j+1):
                if (u ^ v) >> i & 1 and not (x ^ y) >> i & 1:
                    yield Write(t+1, i, x >> i & 1, u >> i & 1, v >> i & 1)
        x, y = u, v


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("level", type=int, choices=(2, 3))
    parser.add_argument("--edit", type=int, help="instead flip a generated lower digit once")
    parser.add_argument("--blocks", type=int, default=1)
    parser.add_argument("--words", nargs=2, help="compare two shorter equal-length words")
    args = parser.parse_args()
    if args.words:
        a, b = args.words
        if len(a) != len(b) or a == b or not 0 < len(a) < args.level or args.edit is not None:
            parser.error("choose distinct equal-length words shorter than the target level")
        x, y = load(a), load(b)
        print("Two storage rays", tap(args.level, seed=x), tap(args.level, seed=y))
        print("  tick   gate A   gate B   old   new A   new B")
        for t, u, v in digit(x, y, args.level, 2*args.blocks):
            if (u ^ v) == 1:
                d = u >> 2
                left, right = f"{u:03b}"[::-1], f"{v:03b}"[::-1]
                print(f"{t:6d}      {left}      {right}     {d}       {d ^ (u&1)}       {d ^ (v&1)}")
        raise SystemExit(0)
    if args.blocks < 1 or (args.edit is not None and not 0 <= args.edit < args.level):
        parser.error("expected a positive block count and an earlier digit")
    events = list(run(args.level, args.blocks, args.edit))
    j = tap(args.level)
    print(f"Digit {args.level} on ray {j}. Results include its two input rays.")
    print("  ray   writes   first tick   site   old   new A   new B")
    for i in range(j-2, j+1):
        selected = [w for w in events if w.ray == i]
        if selected:
            w = selected[0]
            print(f"{i:5d}  {len(selected):7d}  {w.tick:11d}  {w.site:5d}"
                  f"     {w.old}       {w.left}       {w.right}")
        else:
            print(f"{i:5d}        0")
