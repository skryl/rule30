"""A 14-tick false alarm train after unrestricted Rule 30 comparisons."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, MARKER as NARROW
from research.hidden_tile.curtain.hidden_tile_curtain import MARKER, PULSE, SEAM, _query, cutoff, padding, signed, size
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe, gap
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def _columns():
    # Each column is packed with time zero in its low bit. This is the
    # inverse local rule on temporal columns of period fourteen.
    x, y = (1 << 13) - 1, 0
    values = []
    for _ in range(737):
        values.append(x)
        x, y = ((x >> 1) | ((x & 1) << 13)) ^ (x | y), x
    if (x, y) != (values[9], values[8]):
        raise AssertionError("wrong spatial period")
    return values


COLUMNS = _columns()


@lru_cache(maxsize=14)
def _row(phase):
    """Sites -649 through 87. The first 728 bits form a period."""
    return "".join(str((x >> phase) & 1) for x in reversed(COLUMNS))


@lru_cache(maxsize=14)
def _west(phase):
    # Site -1 first, then -2 and so on.
    data = _row(phase)
    return data[:649][::-1] + data[649:728][::-1]


def _terminal(t, left):
    phase = t % 14
    west = _west(phase) * ((-left + 727) // 728)
    return west[:-left][::-1] + _row(phase)[649:] + "010101010"


def _schedule(queries):
    stages = []
    end, duration = 97, 0
    for word, k in reversed(list(queries)):
        binary(word)
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected a nonnegative threshold")
        delay = gap(end + 11)
        ticks = cutoff(len(word), k)
        stages.append((word, k, ticks, delay, end))
        end = size(len(word)) - 11
        duration += ticks + delay
    return stages, duration


def _base(ticks):
    return (-66 * ticks // 728) * 728


def _build(stages, duration, left):
    data = _terminal(duration, left + duration)
    for word, k, ticks, delay, end in stages:
        edge = end - delay
        upper = "12" if edge % 2 == 0 else "21"
        # The inverse scans east to west. Discard its auxiliary western
        # extension. Every retained site reads only the supplied suffix.
        lower = _inverse(data, delay, upper)[3 * delay:] + _stripe(edge, 0)
        data = _inverse(lower, ticks, PULSE)[3 * ticks:]
        data += (WORDS[0] * 9)[-158:] + WORDS[0] * (51 * k)
        data += "".join(BLOCKS[int(b)] for b in reversed(word))
        data += padding(len(word)) + SEAM
    end = size(len(stages[-1][0])) - 11 if stages else 97
    if left + len(data) != end:
        raise AssertionError("wrong installation width")
    return Row(data, left, _west(0), WORDS[0])


def install(queries):
    """The complete finite patch between the fixed 728-bit and 26-bit tails."""
    stages, ticks = _schedule(queries)
    return _build(stages, ticks, _base(ticks))


@dataclass(frozen=True)
class Result:
    start: int
    width: int
    completion: int
    horizon: int
    first: int | None
    short_after_completion: tuple[int, ...]


def replay(queries, *, extra=42, backend="auto", full=False):
    """Use the exact initial light cone by default. Set full for the entire patch."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    stages, duration = _schedule(queries)
    horizon = duration + extra
    start = _base(duration)
    # The preview includes every backward light cone of the sample windows.
    # If the west edge of a cone enters the periodic tail, install it in full.
    row = _build(stages, duration, start if full else max(start, -649 - horizon))
    # Predictions are made only after the entire observed row is installed.
    scheduled, now = None, 0
    for word, k, ticks, delay, _ in reversed(stages):
        h = word.count("1")
        if h < k:
            scheduled = now + cutoff(len(word), h) + 1156
            break
        now += ticks + delay
    windows = [(t, -170, 171) for t in range(duration)]
    windows += [(t, -649, 737) for t in range(duration, horizon + 1)]
    name, data = sample(row, windows, backend)
    suffix = data[duration:]
    data[duration:] = [w[479:650] for w in suffix]
    first = next((t for t, w in enumerate(data) if w == MARKER), None)
    if first != scheduled:
        raise AssertionError(("unexpected report", first, scheduled))
    short = tuple(t for t in range(duration, horizon + 1) if data[t].endswith(NARROW))
    if first is None:
        for t, w in enumerate(suffix, duration):
            if w != _row(t % 14):
                raise AssertionError(("lost terminal field", t))
        if short != tuple(t for t in range(duration, horizon + 1) if t % 14 == 12):
            raise AssertionError(("wrong short alarms", short))
    end = row.start + len(row.data)
    return name, Result(start, end - start, duration, horizon, first, short)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*")
    parser.add_argument("--strict", action="store_true", help="use WORD=THRESHOLD")
    parser.add_argument("--extra", type=int, default=42)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    queries = [_query(x) for x in args.words] if args.strict else signed(args.words)
    print(*replay(queries, extra=args.extra, backend=args.backend, full=args.full))
