"""Same-width Bobbin phase collisions for the moving clock."""
from argparse import ArgumentParser

from research.watch_head_canal.unison.watch_head_canal_unison import PERIOD, SOURCE, age, load

EXAMPLES = {
    11: ("00100", "10000", 77, 58, 68),
    13: ("01010", "10100", 82, 61, 66),
    137: ("011111", "100000", 92, 68, 73),
    143: ("000010", "100000", 77, 68, 73),
    19591: ("011111100001", "000100000110", 173, 131, 136),
}


def replay(m):
    """Verify the literal source halt, full source cycle and physical orbit lag."""
    a, b, end, i, j = EXAMPLES[m]
    if len(a) != len(b):
        raise AssertionError("different input widths")
    yes = list(SOURCE.states(load(a), end))
    no = list(SOURCE.states(load(b), j))
    if len(yes) != end+1 or yes[-1][1]:
        raise AssertionError(("wrong first empty time", a))
    if len(no) != j+1 or not no[j][1] or no[i] != no[j]:
        raise AssertionError(("no certified cycle", b))
    x, y = (age(0, load(bits)) for bits in (a, b))
    d = PERIOD*(x-y)
    if not (x > y and x % m == y % m and d % m == 0):
        raise AssertionError(("phase mismatch", x, y, m))
    return d


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("period", nargs="?", choices=EXAMPLES, type=int, default=143)
    args = parser.parse_args()
    a, b, end, i, j = EXAMPLES[args.period]
    d = replay(args.period)
    print(a, "first empty at", end)
    print(b, "same live state at", i, "and", j)
    print("Moving row reproduced", d, "ticks and sites later, same phase modulo", args.period)


if __name__ == "__main__":
    main()
