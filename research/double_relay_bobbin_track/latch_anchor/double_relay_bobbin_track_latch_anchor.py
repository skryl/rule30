"""Anchor the rate test on the first received pulse and tolerate outages."""

from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import dates


def listen(stamps):
    """Indices of confirming timestamps, keeping only two elapsed times."""
    elapsed = 0
    for i, step in enumerate(gaps(stamps), 1):
        if step << 20 < elapsed < step << 32:
            yield i
        elapsed += step


def main():
    for word in ("00000", "00100"):
        trace = tuple(dates("010", word, 440))
        for kept in ((0, 235, 240), (0, 235, 399), (9, 398, 400)):
            print(word, kept, [kept[i] for i in listen(trace[k] for k in kept)])


if __name__ == "__main__":
    main()
