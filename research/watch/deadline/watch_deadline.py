"""First hit or permanent silence for the seven-site Watched wall.

This is the decision procedure of Rule30/WatchDecide.lean. It reads the
small pace table directly from the proof. Use the usual Watched argument
to place bit zero at physical site 2, or --raw to put it at site 1.
"""

from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from research.general.watched.watched import tick

DEPTH = 87
BASE = 123
LIMIT = 4 * BASE**DEPTH
TABLE = REPO_ROOT.joinpath("Rule30") / "WatchTreePace.lean"


@cache
def tempo():
    """Parse only the leaf, fork and packed subtree syntax of the certificate."""
    text = TABLE.read_text().split("def tempo : Tree :=", 1)[1].split("\n\n", 1)[0]
    tokens = iter(text.replace("(", " ").replace(")", " ").split())

    def parse():
        op = next(tokens)
        r = int(next(tokens))
        if op == ".leaf":
            return r
        if op == ".fork":
            return (parse(), parse())
        if op != "read":
            raise ValueError("unknown tree node")
        s = next(tokens)
        buf = bytes.fromhex(s.removeprefix("0x"))[::-1]

        def decode(pos, depth):
            tag = buf[pos]
            if tag < 128:
                return tag
            if depth == 0:
                raise ValueError("truncated packed subtree")
            offset = buf[pos + 1]
            return (decode(pos + 2, depth - 1), decode(pos + 2 + offset, depth - 1))

        return decode(0, r)

    tree = parse()
    if next(tokens, None) is not None:
        raise ValueError("trailing tree input")
    return tree


def rank(x):
    node = tempo()
    while isinstance(node, tuple):
        node, x = node[x & 1], x >> 1
    return node


def value(raw):
    """Base-123 value of successive ranks, padded on the right with zeros."""
    total = 0
    for i in range(DEPTH):
        total = total * BASE + rank(raw)
        if raw % 128 != 50:
            return total * BASE**(DEPTH - i - 1)
        raw >>= 7
    return total


@dataclass(frozen=True)
class Answer:
    first: int | None
    checked_through: int


def decide(raw):
    """Stop at the first hit or the first nondecreasing four-tick pass."""
    if raw < 0:
        raise ValueError("expected a nonnegative raw word")
    t = 0
    score = value(raw)
    while not raw & 1:
        for c in (0, 1, 1, 1):
            raw = tick(c, raw)
        t += 4
        new = value(raw)
        if new >= score:
            return Answer(None, t)
        score = new
    return Answer(t, t)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=lambda s: int(s, 0), nargs="?", default=0x71A09)
    parser.add_argument("--raw", action="store_true", help="start at site 1")
    args = parser.parse_args()
    if args.input < 0:
        parser.error("input must be nonnegative")
    result = decide(args.input if args.raw else args.input << 1)
    if result.first is None:
        print(f"Silent forever. First nondecreasing pass ends at tick {result.checked_through:,}.")
    else:
        print(f"First 01 at tick {result.first:,}.")


if __name__ == "__main__":
    main()
