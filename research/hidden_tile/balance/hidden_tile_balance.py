"""A fixed Rule 30 detector for count(word, '1') < k and unequal populations."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from subprocess import run

from research.hidden_tile.overview.hidden_tile import WORDS, _BACK, _phase
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PIN = REPO_ROOT.joinpath("hidden_tile_pin")
MARKER = "0010101101010"
CLOCK = tuple(_phase(0, t) for t in range(17))
# Width, phase offset and first layer, low bit west. These are the three
# period-17 segments in Rule30.HiddenTile.Pace.
SHORT = 54, 3, 0x1C6E75AF1B9D6B
MIDDLE = 78, 0, 0x1CA53F47294FD1CA53F4
LONG = 102, 15, 0x1C6E75AF1B9E2BC543884630E2


def _packet(pieces):
    """Install one 828-ray packet in physical west-to-east order."""
    phase = 0
    output = []
    for width, offset, word in pieces:
        for t in range(phase):
            x = word | ((CLOCK[t] & 3) << width)
            word = (x ^ ((x >> 1) | (x >> 2))) % (1 << width)
        output.append(f"{word:0{width}b}"[::-1])
        phase = (phase + offset) % 17
    if phase:
        raise AssertionError("packet has a net phase offset")
    return "".join(reversed(output))


BLOCKS = (_packet([SHORT] * 4 + [LONG] * 6) * 10,
          _packet([SHORT] * 12 + [MIDDLE, LONG]) * 10)
_HEADER = WORDS[0] * 9
HEADER = _HEADER[:89] + "1" + _HEADER[90:]


def _python_pin(ticks):
    """Reference inverse of the timing stripe on all 3*ticks+8 rays."""
    width = 3 * ticks + 8
    cells = bytearray([0x7f] + [0x55] * ((width - 1) // 8))
    for t in reversed(range(ticks)):
        pair = CLOCK[t % 17] >> 24
        for j, byte in enumerate(cells):
            cells[j], pair = _BACK[pair][byte]
    return "".join(f"{b:08b}" for b in reversed(cells))[-width:]


@lru_cache(maxsize=6)
def calibration(ticks):
    """The inverse sees only the clock and duration. Never pass the data bits."""
    if not isinstance(ticks, int) or ticks < 0:
        raise ValueError("expected a nonnegative time")
    if not PIN.is_file():
        return _python_pin(ticks)
    clock = "".join(str(x >> 24) for x in CLOCK)
    seed = run([PIN], input=f"{ticks} {clock}\n", text=True, capture_output=True,
               check=True).stdout.strip()
    if len(binary(seed)) != 3 * ticks + 8:
        raise RuntimeError("invalid timing stripe")
    return seed


def cutoff(length, threshold=None):
    """Clock duration fixed by the number of blocks and the threshold."""
    if not isinstance(length, int) or length < 0:
        raise ValueError("expected a nonnegative length")
    if threshold is None:
        threshold = (length + 1) // 2
    if not isinstance(threshold, int) or threshold < 0:
        raise ValueError("expected a nonnegative threshold")
    return 68 + 7140 * length + 1326 * threshold


def install(word, threshold=None):
    """One literal 8,280-cell replacement per bit. Default is strict minority."""
    n = len(binary(word))
    k = (n + 1) // 2 if threshold is None else threshold
    ticks = cutoff(n, k)
    pad = WORDS[0][-2:] + WORDS[0] * (3 * (17 * k + 2))
    data = "".join(BLOCKS[int(b)] for b in reversed(word))
    return Row(calibration(ticks) + pad + data + HEADER, -4 * ticks - 8, "10", WORDS[0])


def pairs(word):
    """XOR each ordered pair, including the diagonal, in row-major order."""
    return "".join("1" if a != b else "0" for a in binary(word) for b in word)


def nonzero(word):
    """The strict-minority detector on n² pair packets tests unequal populations."""
    return install(pairs(word))


@dataclass(frozen=True)
class Result:
    threshold: int
    cutoff: int
    guaranteed: int | None
    hits: tuple[int, ...]


def replay(word, threshold=None, *, extra=68, backend="auto", unequal=False):
    """Replay every detector tick up to and past the cutoff on an exact cone.

    The theorem guarantees the first hit tick for each positive case.
    Additional later hits on such inputs are possible.
    """
    if extra < 0 or (unequal and threshold is not None):
        raise ValueError("expected nonnegative extra time and a single comparison mode")
    data = pairs(word) if unequal else binary(word)
    k = (len(data) + 1) // 2 if threshold is None else threshold
    row = install(data, k)
    ticks = cutoff(len(data), k)
    windows = [(t, -12, 13) for t in range(ticks + extra + 1)]
    name, words = sample(row, windows, backend)
    hits = tuple(t for t, w in enumerate(words) if w == MARKER)
    # The counts below check the raw orbit after observation. The installer
    # used only length, threshold and the local packet choices.
    h = data.count("1")
    expected = 2 * word.count("1") != len(word) if unequal else h < k
    guaranteed = 1224 + 7140 * len(data) + 1326 * h if expected else None
    if bool(hits) != expected or (expected and guaranteed != hits[0]):
        raise AssertionError((word, k, guaranteed, hits))
    return name, Result(k, ticks, guaranteed, hits)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--threshold", type=int, help="strict threshold, default ceil(length/2)")
    mode.add_argument("--unequal", action="store_true", help="install the ordered-pair expansion")
    cli.add_argument("--extra", type=int, default=68)
    cli.add_argument("--backend", default="auto")
    opts = cli.parse_args()
    print(*replay(opts.word, opts.threshold, extra=opts.extra, backend=opts.backend,
                  unequal=opts.unequal))
