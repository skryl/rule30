"""Listen only for decreases in the spacing of consecutive command pulses."""

from collections import deque
from itertools import pairwise
from operator import index

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock


def gaps(dates):
    for previous, current in pairwise(dates):
        delta = index(current) - index(previous)
        if delta <= 0:
            raise ValueError("timestamps must strictly increase")
        yield delta


def comparisons(durations):
    """The only decisions needing access to actual elapsed time."""
    for d, e in pairwise(durations):
        if min(d, e) <= 0:
            raise ValueError("intervals must be positive")
        yield d > e


def reports(bits):
    """Report the index of the pulse closing the third comparison."""
    history = deque(maxlen=21)
    for i, shortens in enumerate(bits):
        history.append(shortens)
        if len(history) == 21 and history[0] and history[10] and history[20]:
            yield i+2


def listen(dates):
    return reports(comparisons(gaps(dates)))


def main():
    for word in ("00000", "00100"):
        trace = tuple(clock("010", word, 440))
        for source in ("launch", "read"):
            data = [getattr(p, source) for p in trace]
            measured = [(1+i%2)*d for i, d in enumerate(gaps(data))]
            print(word, source, "exact", tuple(listen(data)),
                  "variable", tuple(reports(comparisons(measured))))


if __name__ == "__main__":
    main()
