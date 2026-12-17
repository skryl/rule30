"""A stationary Rule 30 count != threshold detector with one fixed block per bit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, LONG, MIDDLE, PIN, SHORT, _packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

MARKER = "010101101"
END = _packet([SHORT] * 7 + [LONG] * 2 + [MIDDLE] * 10)


def _python_pin(ticks):
    width = 3 * ticks + 8
    cells = bytearray([0x82] + [0xaa] * ((width - 1) // 8))
    for t in reversed(range(ticks)):
        pair = CLOCK[t % 17] & 3
        for i, c in enumerate(cells):
            cells[i], pair = _BACK[pair][c]
    return "".join(f"{b:08b}" for b in reversed(cells))[-width:]


@lru_cache(maxsize=6)
def calibration(ticks):
    """Prepare the lower contact against the period-17 clock."""
    if not isinstance(ticks, int) or ticks < 0:
        raise ValueError("expected nonnegative time")
    if not PIN.is_file():
        return _python_pin(ticks)
    clock = "".join(str(c & 3) for c in CLOCK)
    seed = run([PIN, "--difference"], input=f"{ticks} {clock}\n", text=True,
               capture_output=True, check=True).stdout.strip()
    if len(binary(seed)) != 3 * ticks + 8:
        raise RuntimeError("invalid timing stripe")
    return seed


def stop(length, threshold):
    if not isinstance(length, int) or length < 0:
        raise ValueError("expected nonnegative length")
    if not isinstance(threshold, int) or threshold < 0:
        raise ValueError("expected nonnegative threshold")
    return 1258 + 7140 * length + 1326 * threshold


def install(word, threshold):
    """Use a single literal block per bit to test count(word, '1') != threshold."""
    ticks = stop(len(binary(word)), threshold)
    data = "".join(BLOCKS[int(b)] for b in reversed(word))
    patch = calibration(ticks) + END + WORDS[0] * (51 * threshold) + data + HEADER
    return Row(patch, -4 * ticks - 22, "01", WORDS[0])


def twice(word):
    return "".join(b * 2 for b in binary(word))


def nonzero(word):
    """Test unequal populations by writing every block twice."""
    return install(twice(word), len(word))


@dataclass(frozen=True)
class Result:
    threshold: int
    stop: int
    first: int | None
    hits: tuple[int, ...]


def replay(word, threshold=None, *, extra=68, backend="auto"):
    """Check every stationary tick through stop+16 and additional ticks.

    Omit the threshold to use the local two-copy unequal-populations test.
    """
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    if threshold is None:
        data, k = twice(word), len(word)
    else:
        data, k = binary(word), threshold
    ticks = stop(len(data), k)
    row = install(data, k)
    windows = [(t, -11, 9) for t in range(ticks + 17 + extra)]
    name, observed = sample(row, windows, backend)
    hits = tuple(t for t, value in enumerate(observed) if value == MARKER)
    # Counts are used only to check the raw orbit after the replay.
    h = data.count("1")
    if h < k:
        first = 1224 + 7140 * len(data) + 1326 * h
    elif k < h:
        first = ticks + 16
    else:
        first = None
        if any(value[:8] != "01010101" for value in observed[ticks + 10:]):
            raise AssertionError("lost tied pin")
    if (hits[0] if hits else None) != first:
        raise AssertionError((word, k, first, hits))
    return name, Result(k, ticks, first, hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--threshold", type=int, help="omit to test unequal populations")
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.word, args.threshold, extra=args.extra, backend=args.backend))
