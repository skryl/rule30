"""All comparison stages rearm, including after a genuine full report."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, MARKER as NARROW
from research.hidden_tile.curtain.hidden_tile_curtain import MARKER, PULSE, SEAM, _query, cutoff, padding, signed, size
from research.hidden_tile.restart.hidden_tile_restart import _inverse, _stripe
from research.hidden_tile.siren.hidden_tile_siren import _base, _row, _schedule, _terminal, _west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def loss(k):
    return max(0, 170 * k - 136)


def _rewind(data, duration, cut):
    if duration == 0:
        return data
    tone = "12" if (cut - duration) % 2 == 0 else "21"
    return _inverse(data, duration, tone)[3 * duration:]


def _assemble(queries, *, extra=None):
    stages, basic = _schedule(queries)
    duration = basic + sum(9 * loss(k) for _, k, *_ in stages)
    start = _base(duration)
    left = start if extra is None else max(start, -649 - duration - extra)
    data = _terminal(duration, left + duration)
    elapsed = duration
    states = []
    for word, k, ticks, delay, end in stages:
        states.append((elapsed, left + elapsed, data))
        edge = end - delay
        lower = _rewind(data, delay, end)
        waiting = 9 * loss(k)
        covered = _rewind(lower, waiting, edge) + _stripe(edge - waiting, 0)
        data = _inverse(covered, ticks, PULSE)[3 * ticks:]
        data += (WORDS[0] * 9)[-158:] + WORDS[0] * (51 * k)
        data += "".join(BLOCKS[int(b)] for b in reversed(word))
        data += padding(len(word)) + SEAM
        elapsed -= ticks + waiting + delay
        if left + elapsed + len(data) != size(len(word)) - 11:
            raise AssertionError("incorrect stage size")
    return Row(data, left, _west(0), WORDS[0]), duration, stages[::-1], states[::-1]


def install(queries):
    return _assemble(queries)[0]


@dataclass(frozen=True)
class Result:
    completion: int
    restarts: tuple[int, ...]
    reports: tuple[int, ...]
    terminal_pulses: tuple[int, ...]


def replay(queries, *, extra=42, backend="auto", full=False):
    """Replay all ticks and recoveries, continuing after every real report."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row, duration, stages, states = _assemble(queries, extra=None if full else extra)
    windows = [(t, -170, 171) for t in range(duration)]
    windows += [(t, -649, 737) for t in range(duration, duration + extra + 1)]
    for t, left, data in reversed(states):
        windows.insert(t, (t, left, len(data)))
    name, samples = sample(row, windows, backend)
    for t, _, data in states:
        if samples.pop(t) != data:
            raise AssertionError(("missed recovery", t))
    for t, data in enumerate(samples[duration:], duration):
        if data != _row(t % 14):
            raise AssertionError(("lost terminal field", t))
        samples[t] = data[479:650]
    hits = tuple(t for t, w in enumerate(samples) if w == MARKER)
    start = 0
    for (word, k, *_), (stop, _, _) in zip(stages, states):
        # Only the independent checks compute a population.
        h = word.count("1")
        found = tuple(t for t in hits if start <= t < stop)
        first = start + cutoff(len(word), h) + 1156
        if (h >= k and found) or (h < k and found[:1] != (first,)):
            raise AssertionError(("wrong comparison", start, stop, word, k, found))
        if h + 1 == k and len(found) != 1:
            raise AssertionError(("expected exactly one report", found))
        start = stop
    short = tuple(t for t, w in enumerate(samples) if t >= duration and w.endswith(NARROW))
    if short != tuple(t for t in range(duration, duration + extra + 1) if t % 14 == 12):
        raise AssertionError(("unexpected terminal pulses", short))
    if any(t >= duration for t in hits):
        raise AssertionError(("terminal false report", hits))
    return name, Result(duration, tuple(t for t, _, _ in states), hits, short)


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
