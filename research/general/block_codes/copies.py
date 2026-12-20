"""Test a whole row for disjoint copies of one word with arbitrary zero gaps."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def _find(row, width):
    word = row[:width].ljust(width, "0")
    padded = row.ljust(len(row) + width - 1, "0")
    starts = []
    i = 0
    while i != -1:
        if not padded.startswith(word, i):
            return None
        starts.append(i)
        i = row.find("1", i + width)
    return word, tuple(starts)


def copies(bits, width):
    """Start at the first high. Offsets need not be multiples of width."""
    row = binary(bits).strip("0")
    if width < 2 or not row:
        raise ValueError("need a nonzero row and width at least two")
    return _find(row, width)


def shortest(bits):
    """Greedily test every width below the full occupied span."""
    row = binary(bits).strip("0")
    if not row:
        raise ValueError("need a nonzero row")
    for width in range(2, len(row)):
        result = _find(row, width)
        if result is not None:
            return result
    return row.ljust(2, "0"), (0,)


def last_possible(span):
    """Last t ≥ 17 allowing copies on some seed of this span, if any."""
    if span < 1:
        raise ValueError("a nonempty seed needs positive span")
    last = (span + (4 if span % 3 == 2 else 0)) // 2
    return last if last >= 17 else None


def witness(span):
    """One seed with repetitions at every attainable t ≥ 17."""
    if last_possible(span) is None:
        return None
    if span % 3 == 2:
        return "100" * (span // 3) + "11"
    return "1" * (span - 2) + "01"


def exceptional(span, tick):
    """All normalized seeds for late times strictly beyond half the span."""
    if span < 1 or tick < 17 or 2*tick <= span:
        raise ValueError("need positive span, tick ≥ 17 and twice the tick above the span")
    seeds = []
    if span % 3 == 2 and 2*tick <= span + 4:
        seeds.append("100" * (span // 3) + "11")
    if span % 6 == 5 and 2*tick <= span + 2:
        seeds.append("101110" * ((span - 17)//6) + "11000001110011001")
    return tuple(seeds)


def schedule(seed, backend="auto"):
    """All repetitions of this seed at t ≥ 17, using only tick seven."""
    data = binary(seed).strip("0")
    if not data:
        raise ValueError("need a nonzero seed")
    _, (row,) = sample(Row(data), [(7, -7, len(data) + 14)], backend)
    # A witness can be trimmed to end at a high. Any trailing zeros
    # can be put into the gaps instead. At least 20 blanks are needed.
    last = 16
    for width in range(1, (len(row) - 20) // 2 + 1):
        if row[width - 1] != "1":
            continue
        candidate = _find(row, width)
        if candidate is None:
            continue
        _, starts = candidate
        gap = min(b - a - width for a, b in zip(starts, starts[1:]))
        last = max(last, 7 + gap // 2)
    return range(17, last + 1)


def replay(seed, times, backend="auto"):
    data = binary(seed).strip("0")
    if not data:
        raise ValueError("need a nonzero seed")
    ticks = sorted(set(times))
    engine, rows = sample(Row(data), [(t, -t, len(data)+2*t) for t in ticks], backend)
    return engine, [(t, row, *shortest(row)) for t, row in zip(ticks, rows)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", default="1")
    parser.add_argument("--ticks", type=int, nargs="+", default=[1, 3, 7, 8, 16, 17, 64])
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--span", type=int, help="replay the last two possible ages and the next tick")
    parser.add_argument("--at", type=int, help="list all seeds at a late tick beyond half --span")
    args = parser.parse_args()
    if args.at is not None:
        if args.span is None:
            parser.error("--at requires --span")
        try:
            seeds = exceptional(args.span, args.at)
        except ValueError as error:
            parser.error(str(error))
        print(len(seeds), "seeds up to translation")
        for seed in seeds:
            engine, ((_, _, word, offsets),) = replay(seed, [args.at], args.backend)
            print(seed, engine, "width", len(word), "starts", offsets)
        return
    if args.span is not None:
        last = last_possible(args.span)
        if last is None:
            print("No seed of this span admits disjoint copies at or after 17.")
            return
        args.seed = witness(args.span)
        args.ticks = [7, max(17, last - 1), last, last + 1]
        print("seed", args.seed)
    late = schedule(args.seed, args.backend)
    print("Repetitions from tick 17 onward", f"17 through {late[-1]}" if late else "none")
    engine, results = replay(args.seed, args.ticks, args.backend)
    print("runner", engine)
    print("  tick    span   width  starts relative to first high")
    for t, row, word, starts in results:
        print(f"{t:6} {len(row):7} {len(word):7}  {starts}")


if __name__ == "__main__":
    main()
