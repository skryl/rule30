"""Replay a stationary Rule 30 delay line on an exact, compact light cone."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary, compile_trace


@dataclass(frozen=True)
class Replay:
    backend: str
    spacing: int
    patch: Row
    words: tuple


def install(bits, passes=1, *, spare="", backend="auto"):
    """Put the first writer at -passes*2**w and the final reader at 0.

    With a spare prefix, extend the target row to the west then pull it
    back with a blank right exterior. The last w sites are unchanged.
    """
    w = len(binary(bits))
    binary(spare)
    if not w or passes < 1:
        raise ValueError("choose a nonempty word and at least one pass")
    distance = passes << w
    target = compile_trace(bits).data
    raw = preload(spare+target, distance, (0,), backend) if spare else target
    if not raw.endswith(target):
        raise AssertionError("unexpected change to the writer")
    return Row(raw, 1-distance-len(raw))


def replay(bits, passes=1, *, spare="", flip=None, backend="auto"):
    """Check every bit and all rays covered by the delay proof.

    flip=(station, tick) is a one-cell intervention. Station 0 is the
    initial writer. The final reader has index passes. The optional edit
    is for diagnosis only. No interventions are used in an ordinary run.
    """
    patch = install(bits, passes, spare=spare, backend=backend)
    w = len(bits)
    spacing = 1 << w
    if flip is not None and (len(flip) != 2 or flip[0] not in range(passes)
                             or flip[1] not in range(w)):
        raise ValueError("edit a writer and choose a tick in the word")
    change = None if flip is None else (spacing*flip[0]+flip[1], spacing*(flip[0]-passes))
    windows = []
    for i in range(passes+1):
        x = spacing*(i-passes)
        if i:
            _, early = first(patch, "1", spacing*i-1, backend, site=x, flip=change)
            if early is not None:
                raise AssertionError(("early activity", i, early))
        # The full protected region has w cells at each local tick.
        windows.extend((spacing*i+t, x+t-w+1, w) for t in range(w))
    name, hits = sample(patch, windows, backend, flip=change)
    if spare and flip is None:
        # Directly check the extra terminal prefix, outside the repeated region.
        end = spare+compile_trace(bits).data
        _, (actual,) = sample(patch, [(spacing*passes, 1-len(end), len(end))], backend)
        if actual != end:
            raise AssertionError(("bad projection", end, actual))
    words = []
    for i in range(passes+1):
        cells = list(map(int, compile_trace(bits).data))
        word = []
        for t in range(w):
            row = list(map(int, hits[w*i+t]))
            # orbits.sample applies flips immediately after the stated tick.
            if flip is not None and t == flip[1] and i >= flip[0]:
                cells[w-1-t] ^= 1
                if i == flip[0]:
                    row[w-1-t] ^= 1
            # On a later station, the edited ray reaches western sites
            # before local tick flip[1]. Compare just the untouched rays
            # until it reaches the site itself.
            cut = w-flip[1] if flip and i > flip[0] and t < flip[1] else 0
            if row[cut:] != cells[cut:]:
                raise AssertionError(("bad station", i, t, row, cells))
            word.append(str(row[w-1-t]))
            cells = [a ^ (b | c) for a, b, c in zip(cells, cells[1:]+[0], cells[2:]+[0, 0])]
        words.append("".join(word))
    return Replay(name, spacing, patch, tuple(words))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="binary word, one cell per ordinary tick")
    parser.add_argument("--passes", type=int, default=1)
    parser.add_argument("--spare", default="", help="additional western target sites")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("WRITER", "TICK"))
    args = parser.parse_args()
    try:
        z = replay(args.bits, args.passes, spare=args.spare, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(z.backend, "initial patch", z.patch.start, z.patch.data)
    for i, word in enumerate(z.words):
        print("site", (i-args.passes)*z.spacing, "at tick", i*z.spacing, word)


if __name__ == "__main__":
    main()
