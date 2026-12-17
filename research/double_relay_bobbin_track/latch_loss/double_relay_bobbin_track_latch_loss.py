"""Three-date latch detector with both missed pulses and drifting rate."""

from itertools import islice, pairwise

from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import dates


def listen(stamps):
    """Yield closing indices. The thinning schedule is unknown to this code."""
    for i, (a, b) in enumerate(pairwise(gaps(stamps)), 2):
        if b << 20 < a < b << 38:
            yield i


def main():
    for word in ("00000", "00100"):
        for stride in (1, 2, 3):
            source = dates("010", word, 440)
            retained = islice(source, 0, None, stride)
            print(word, stride, [i*stride for i in listen(retained)])


if __name__ == "__main__":
    main()
