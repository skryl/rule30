"""Compile any of 1007 consecutive first-trial dates at site 3."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.chord.quick_stop_chord import board
from research.quick_stop.free.quick_stop_free import encode, install, raw, verify

LIMIT = 1006


def compile_many(indices, backend="auto", *, uniform=False):
    """Sample a single reference, with a different starting row for each desired delay."""
    ordered = sorted(set(indices), reverse=True)
    if not ordered or not 0 <= ordered[-1] <= ordered[0] <= LIMIT:
        raise ValueError("choose an index between 0 and 1006")
    master = install(board(67).initial(66))
    windows = [(11*(LIMIT-i), 21, 11*(LIMIT if uniform else i)+5) for i in ordered]
    _, rows = sample(master, windows, backend)
    for i, bits in zip(ordered, rows):
        mask = (1 << len(bits))-1
        word = int(bits[::-1], 2) ^ ((SEED >> 20) & mask)
        yield i, format(word, f"0{len(bits)}b")[::-1]


@dataclass(frozen=True)
class Result:
    backend: str
    width: int
    misses: int
    warning: int
    first: int


def check(i, word, backend="auto"):
    """Restart from the compiled finite input. Read the autonomous orbit from tick zero."""
    mode, rows = raw(encode(word), i+9, backend)
    result = verify(mode, rows)
    bits = "".join(r[20] for r in rows)
    lead = next((t for t in range(4, len(bits)) if bits[t-4:t+1] in ("01101", "11100")), None)
    if (lead, result.launch, result.stop) != (11*i+5, i, 11*i+32):
        raise AssertionError((i, lead, result.launch, result.stop))
    return Result(mode, len(word), i, lead, result.stop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="*", default=[0, 123, 500, LIMIT])
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--uniform", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    indices = range(LIMIT+1) if args.all else args.indices
    for index, data in compile_many(indices, args.backend, uniform=args.uniform):
        print(check(index, data, args.backend), flush=True)
        if args.show:
            print(data)
