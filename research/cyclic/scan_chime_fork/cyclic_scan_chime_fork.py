"""One physical bit can turn the Chime detector on or off."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_chime.cyclic_scan_chime import SIGNAL
from research.hidden_tile.difference.hidden_tile_difference import install, stop, twice
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Fork:
    tick: int
    raw: str
    original: int | None
    edited: int | None
    through: int


def compare(word, k, *, backend="auto", extra=68):
    """Compare two full orbits, changing only site -6 at the contact on one."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row = install(word, k)
    a = stop(len(word), k)
    end = a+23+extra
    # Include the whole locking stripe once, at a+23, and read -4 every tick.
    windows = [(t, -23, 20) if t == a+23 else (t, -6, 3)
               for t in range(end+1)]

    def run(change):
        _, data = sample(row, windows, backend, flip=change)
        if len(data) != end+1:
            raise AssertionError("missing ticks")
        # The sample at the edit itself is pre-flip. The monitored cell is untouched.
        column = "".join(r[-1] for r in data)
        i = column.find(SIGNAL)
        return data[a+3][0], column, None if i < 0 else i, data[a+23]

    pin, left, first, _ = run(None)
    raw, right, second, stripe = run((a+3, -6))
    if pin != raw or left[:a+5] != right[:a+5]:
        raise AssertionError("changed the past or an unreachable sample")

    # Derive predicted values only after testing both complete columns.
    count = word.count("1")
    if count < k:
        early = 1223+7140*len(word)+1326*count
        expect = early, early
    elif count == k:
        expect = None, a+1
        if pin != "0" or right[a:a+10] != "0000100111":
            raise AssertionError("wrong tied contact")
    else:
        expect = a+15, None
        if (pin != "1" or right[a:a+24] != "011000110111100110100001"
                or stripe != "01"*10 or "0" in right[a+23:]):
            raise AssertionError("missing locking stripe")
    if (first, second) != expect:
        raise AssertionError((word, k, first, second, expect))
    return Fork(a+3, pin, first, second, end)


def replay(walk, **kwargs):
    return compare(twice(walk), len(walk), **kwargs)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", help="signed Rise walk or raw threshold input")
    cli.add_argument("--threshold", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.threshold is None:
        print(replay(args.word, backend=args.backend))
    else:
        print(compare(args.word, args.threshold, backend=args.backend))
