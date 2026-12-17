"""A live threshold comparison writes one bit for a second Rule 30 gate."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK
from research.hidden_tile.curtain.hidden_tile_curtain import SEAM, cutoff, padding, size
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

TAG = "0010101101010"
MARKER = TAG.ljust(32, "0") + TAG.ljust(160, "0") + "1"
DRIVE = "".join(str(((x >> 25) & 1) + 2 * (x & 1)) for x in CLOCK)


def install(word, k=1, controls="000"):
    """Only the eastern region depends on the payload at fixed length."""
    n = len(binary(word))
    if len(binary(controls)) != 3:
        raise ValueError("expected three control bits B,C,D")
    if not isinstance(k, int) or k < 0:
        raise ValueError("expected a nonnegative threshold")
    b, c, d = map(int, controls)
    t = cutoff(n, k) - 24
    target = _stripe(-198, -194) + MARKER[:-1]
    tape = _inverse(target, 1, str(d + 2 * c) * 2) + f"{d}{c}{1 - b}"
    west = _inverse(tape, t, DRIVE)
    east = (WORDS[0] * 9)[-157:] + WORDS[0] * (51 * k)
    east += "".join(BLOCKS[int(x)] for x in reversed(word)) + padding(n) + SEAM
    row = Row(west + east, -202 - 4 * t, "01", WORDS[0])
    if row.start + len(west) != -t or -t + len(east) != size(n) + 12:
        raise AssertionError("incorrect patch length")
    return row


@dataclass(frozen=True)
class Result:
    write: int
    generated: int
    stored: int
    reports: tuple[int, ...]
    flip_generated: bool
    flip_stored: bool


def replay(word, k=1, controls="000", *, extra=18, backend="auto"):
    """Two separate intervention runs test both live outputs."""
    row = install(word, k, controls)
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    t = cutoff(len(word), k) - 24
    h = word.count("1")
    if k > h + 1:
        raise ValueError("the proof requires population at least k-1")
    name, samples = sample(row, [(q, -194, 195) for q in range(t + extra + 2)], backend)
    b, c, d = map(int, controls)
    e = int(h >= k)
    r = b ^ e
    answer = d ^ (c | r)
    hits = tuple(q for q, s in enumerate(samples) if s[:193] == MARKER)
    if samples[t - 1][191:] != f"{c ^ b}{b}0{e}":
        raise AssertionError(("missed comparison", samples[t - 1][191:]))
    if samples[t][191:194] != f"{d}{c}{r}":
        raise AssertionError(("missed write", samples[t][191:194]))
    if hits != (t + 1,) * answer or int(samples[t + 1][192]) != answer:
        raise AssertionError(("incorrect verdict", hits, answer))
    changed = []
    for flip in ((t - 1, 0), (t, -1)):
        _, (output,) = sample(row, [(t + 1, -194, 193)], backend, flip=flip)
        if output != MARKER[:-1] + str(d ^ (c | (1 - r))):
            raise AssertionError(("incorrect intervention", flip, output))
        changed.append(output == MARKER)
    return name, Result(t, e, r, hits, *changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--threshold", type=int, default=1)
    parser.add_argument("--controls", default="000", help="B,C,D in order")
    parser.add_argument("--extra", type=int, default=18)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.word, args.threshold, args.controls, extra=args.extra, backend=args.backend))
