"""Unbounded lists of strict comparisons at a stationary Rule 30 detector."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, MIDDLE, SHORT, _packet
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe, gap
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

MARKER = (WORDS[0] * 9)[-158:] + "0010101101010"
SEAM = f"{0x2AD4:026b}"[::-1]
PULSE = "".join(str(x >> 24) for x in CLOCK)


def budget(n):
    return 34 * (n + 1)


def size(n):
    return 195 + 1140 * n + 16 * budget(n)


def cutoff(n, k):
    return 116 * budget(n) + 7140 * n + 1326 * k


@lru_cache(maxsize=34)
def _east(piece, phase):
    """One cold piece from east to west, at its installed clock phase."""
    width, _, x = piece
    for t in range(phase):
        z = x | ((CLOCK[t] & 3) << width)
        x = (z ^ ((z >> 1) | (z >> 2))) % (1 << width)
    return f"{x:0{width}b}"


def _history(top):
    # History bit r is r ticks before the terminal row. In the eastward
    # chase, a ray terminating at q is at position q-r at that tick.
    mask = (1 << (top + 6)) - 1
    even = (int("10" * (top + 6), 2) >> 1) & mask
    return [even ^ mask if (top + i) % 2 else even for i in range(8, -1, -1)], mask


def _extend(history, mask, top, q, digits):
    """Append terminal rays from q downwards. Stop at the first alarm."""
    for bit in digits:
        if q <= -170:
            return False
        # The earlier value on this ray is the later value XOR the OR of
        # its two upper neighbors at the earlier tick. Parallel prefix XOR
        # gives all earlier values from one terminal sign and two histories.
        x = ((history[-1] | history[-2]) & ~1) | int(bit)
        shift = 1
        while shift < mask.bit_length():
            x ^= x << shift
            shift *= 2
        history.append(x & mask)
        lag = q + 170
        if q <= top - 165 and all((history[-i - 1] >> lag) & 1 == int(b)
                                  for i, b in enumerate(MARKER)):
            return True
        q -= 1
    return False


@lru_cache(maxsize=16)
def choices(n):
    """Quiet short/middle choices. All arguments and decisions are length-only."""
    top = size(n) - 11
    history, mask = _history(top)
    header = SEAM[::-1] + _east(SHORT, 0)[:6]
    if _extend(history, mask, top, top - 1, header):
        raise AssertionError("alarm before the first choice")
    q, phase = top - 1 - len(header), 0
    pieces = []
    for _ in range(budget(n)):
        for piece in (SHORT, MIDDLE):
            nxt = (phase + piece[1]) % 17
            segment = _east(piece, phase)[6:] + _east(SHORT, nxt)[:6]
            trial = history[-171:]
            if not _extend(trial, mask, top, q, segment):
                history, phase, q = trial, nxt, q - len(segment)
                pieces.append(piece)
                break
        else:
            raise AssertionError("both quiet branches blocked")
    if q >= -170:
        raise AssertionError("the first half does not cover the detector")
    return tuple(pieces)


def padding(n):
    first = choices(n)
    second = tuple(MIDDLE if s == SHORT else SHORT for s in first)
    return _packet(first + second)


@dataclass(frozen=True)
class Loaded:
    word: str
    threshold: int
    row: Row
    delay: int

    @property
    def duration(self):
        return cutoff(len(self.word), self.threshold) + self.delay


def _plant(word, k, next_row):
    n = len(word)
    ticks = cutoff(n, k)
    east = next_row.start + len(next_row.data)
    delay = gap(east + 11)
    edge = east - delay
    upper = "12" if edge % 2 == 0 else "21"
    lower = _inverse(next_row.data, delay, upper) + _stripe(edge, 0)
    patch = _inverse(lower, ticks, PULSE)
    patch += (WORDS[0] * 9)[-158:] + WORDS[0] * (51 * k)
    patch += "".join(BLOCKS[int(b)] for b in reversed(word)) + padding(n) + SEAM
    start = next_row.start - 4 * (delay + ticks)
    if start + len(patch) != size(n) - 11:
        raise AssertionError("misaligned comparison")
    return Loaded(word, k, Row(patch, start, "01", WORDS[0]), delay)


def _prepare(queries):
    queries = list(queries)
    for word, k in queries:
        binary(word)
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected a nonnegative threshold")
    final = Row(_stripe(-22, -5), -22, "01", WORDS[0])
    stages = []
    row = final
    for word, k in reversed(queries):
        stage = _plant(word, k, row)
        row = stage.row
        stages.append(stage)
    return stages[::-1], final


def install(queries):
    """One unedited seed for a list of (binary word, threshold) queries."""
    stages, final = _prepare(queries)
    return stages[0].row if stages else final


def signed(fields):
    """A strict test for a shortfall of either sign, skipping empty fields."""
    queries = []
    for word in fields:
        if binary(word):
            k = (len(word) + 1) // 2
            queries.extend(((word, k), (word.translate(str.maketrans("01", "10")), k)))
    return queries


@dataclass(frozen=True)
class Result:
    patch_size: int
    horizon: int
    restarts: tuple[int, ...]
    scheduled: int | None
    first: int | None


def replay(queries, *, extra=68, backend="auto"):
    """Compare a full handoff patch and every detector tick on the real orbit."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    stages, final = _prepare(queries)
    row = stages[0].row if stages else final
    now = 0
    scheduled = None
    handoffs = []
    for i, stage in enumerate(stages):
        # The entire row has already been installed. Counts are predictions.
        h = stage.word.count("1")
        if h < stage.threshold:
            scheduled = now + cutoff(len(stage.word), h) + 1156
            break
        now += stage.duration
        nxt = stages[i + 1].row if i + 1 < len(stages) else final
        handoffs.append((now, nxt))
    horizon = sum(s.duration for s in stages) + extra
    windows = [(t, -170, 171) for t in range(horizon + 1)]
    for t, nxt in reversed(handoffs):
        windows.insert(t, (t, nxt.start, len(nxt.data)))
    name, data = sample(row, windows, backend)
    for t, nxt in handoffs:
        if data.pop(t) != nxt.data:
            raise AssertionError(("handoff mismatch", t))
    first = next((i for i, w in enumerate(data) if w == MARKER), None)
    if scheduled is None:
        if first is not None:
            raise AssertionError(("false hit", first))
        if any(w[:165] != _stripe(-170, -5) for w in data[now:]):
            raise AssertionError("lost the terminal stripe")
    elif first != scheduled:
        raise AssertionError(("wrong first hit", scheduled, first))
    return name, Result(len(row.data), horizon, tuple(t for t, _ in handoffs), scheduled, first)


def _query(text):
    word, k = text.rsplit("=", 1)
    return word, int(k)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", metavar="WORD")
    parser.add_argument("--strict", action="store_true", help="use WORD=THRESHOLD queries")
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    jobs = [_query(w) for w in args.words] if args.strict else signed(args.words)
    print(*replay(jobs, extra=args.extra, backend=args.backend))
