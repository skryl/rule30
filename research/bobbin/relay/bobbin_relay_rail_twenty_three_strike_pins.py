"""Sample and invert the primary operands on an activated period-23 array.

Forward simulation on the strip uses the converter's proven incoming pair.
The separate light-cone check evolves both backgrounds and the converter.
Inversion computes omitted masks externally and is only a readout test.
"""
from argparse import ArgumentParser
from collections.abc import Iterator
from itertools import islice

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import cut, patch
from research.general.orbits.orbits import cone, sample


def words(k: int, data: str, through: int) -> Iterator[str]:
    """Primary operands of the first len(data) tiles through the given tick."""
    if not data or through < 0:
        raise ValueError("expected nonempty binary word and nonnegative time")
    row = patch(k, data)
    end = cut(k)
    pins = [end+4+372*i for i in range(len(data))]
    w = int(cone(row, -5-372*(len(data)-1), end), 2)
    mask = (1 << (pins[-1]+1))-1
    for t in range(through+1):
        yield "".join(str(w >> j & 1) for j in pins)
        w = (w ^ ((w << 1) | (w << 2) | (1 if t % 2 else 3))) & mask


def restore(k: int, current: str, t: int) -> str:
    """Append a trial zero. Its observed output gives the mask for either digit."""
    if not current or set(current)-{"0", "1"} or t < 0:
        raise ValueError("expected nonempty binary word and nonnegative time")
    original = ""
    for b in current:
        word = next(islice(words(k, original+"0", t), t, None))
        original += str(int(word[-1]) ^ int(b))
    return original


def replay(k: int, data: str, through: int, backend="auto") -> tuple[str, list[str]]:
    expected = list(words(k, data, through))
    queries = ((t, t-5-372*i, 1) for t in range(through+1) for i in range(len(data)))
    engine, cells = sample(patch(k, data), queries, backend)
    actual = ["".join(cells[i:i+len(data)]) for i in range(0, len(cells), len(data))]
    if expected != actual:
        raise AssertionError("strip projection differs from the original orbit")
    if restore(k, actual[-1], through) != data:
        raise AssertionError("inverse failed")
    return engine, actual


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="11010100")
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--through", type=int, default=3400)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, views = replay(args.delay, args.data, args.through, args.backend)
    print(f"{engine}, {len(views)} snapshots, tick {args.through}")
    print(f"inputs {args.data}, outputs {views[-1]}, restored {restore(args.delay, views[-1], args.through)}")


if __name__ == "__main__":
    main()
