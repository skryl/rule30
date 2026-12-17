"""Detect the Track latch with a rolling window of three consecutive dates."""

from itertools import accumulate, pairwise

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps


def listen(dates):
    """Yield the zero-based index of each closing pulse. Units are arbitrary."""
    for i, (first, second) in enumerate(pairwise(gaps(dates)), 2):
        if second << 26 < first < second << 45:
            yield i


def main():
    for word in ("00000", "00100"):
        trace = tuple(clock("010", word, 440))
        for source in ("launch", "read"):
            dates = tuple(getattr(p, source) for p in trace)
            distorted = accumulate((x*(1 if i % 2 else 64)
                                    for i, x in enumerate(gaps(dates))), initial=17)
            print(word, source, tuple(listen(dates)), tuple(listen(distorted)))


if __name__ == "__main__":
    main()
