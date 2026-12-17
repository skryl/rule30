"""Physical NOR handoff from a computed answer to a new pair of commands.

By default run the one-site orbit. Use --early to flip its first
selector output or --late to flip the intermediate gate output.
Either test redirects the update at the next command pair.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.nor_router.nor_router import advance, gate, install, site


@dataclass(frozen=True)
class Link:
    index: int
    tick: int
    address: int
    first: int
    intermediate: int
    used: int
    original: tuple
    result: tuple
    answers: tuple


def links(count, changes=None):
    """One continuous run with optional choices (early, x, y, s).

    Set early=True to write s at the first output, early=False to
    write 1-s at the second output. The initial second commands are
    replaced with x and y at the second output in either test.
    """
    if changes is None:
        changes = {}
    row, t = 1, 0
    for i in range(count):
        u = 803 + 80 * i
        j = -1046 - 160 * i
        early, x, y, s = changes.get(i, (True, 1, 1, 0))
        if any(bit not in (0, 1) for bit in (early, x, y, s)):
            raise ValueError("all choices must be bits")
        while t < u - 1:
            row, t = advance(row), t + 1
        if gate(row, t, j + 35) != (1, 1, 0):
            raise AssertionError("missing first writer")
        row, t = advance(row), t + 1
        if tuple(site(row, t, k) for k in (j + 14, j + 23, j + 34)) != (1, 0, 0):
            raise AssertionError("wrong first pair")
        if early and s:
            row = install(row, t, j + 34, 1)
        first = site(row, t, j + 34)
        for delay, offset in ((12, 23), (15, 14)):
            while t < u + delay:
                row, t = advance(row), t + 1
            if gate(row, t, j + offset) != (first, 0, 1 - first):
                raise AssertionError("failed fan-out")
        row, t = advance(row), t + 1
        intermediate = site(row, t, j + 13)
        original = (site(row, t, j), site(row, t, j + 4))
        if intermediate != 1 - first or original != (1, 1):
            raise AssertionError("second interface changed")
        row = install(install(row, t, j, x), t, j + 4, y)
        if not early:
            row = install(row, t, j + 13, 1 - s)
        used = site(row, t, j + 13)
        while t < u + 32:
            row, t = advance(row), t + 1
        right, a, high = gate(row, t, j + 4)
        while t < u + 34:
            row, t = advance(row), t + 1
        left, b, low = gate(row, t, j)
        if a or b or left != (x ^ used) or right != (y ^ (1 - used)):
            raise AssertionError("failed conditional update")
        yield Link(i, u, j, first, intermediate, used, original,
                   (left, right), (low, high))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=2)
    when = parser.add_mutually_exclusive_group()
    when.add_argument("--early", action="store_true")
    when.add_argument("--late", action="store_true")
    args = parser.parse_args()
    if args.count < 1:
        parser.error("count must be positive")
    changed = {0: (args.early, 1, 1, 1)} if args.early or args.late else {}
    for link in links(args.count, changed):
        t, j = link.tick, link.address
        print(f"Tick {t} first result {link.first} at {j + 34}.")
        print(f"Tick {t+16} second result {link.intermediate} at {j + 13}, "
              f"selector used {link.used}.")
        print(f"Commands {j} and {j+4} start at {link.original}, "
              f"become {link.result} and give answers {link.answers}.")


if __name__ == "__main__":
    main()
