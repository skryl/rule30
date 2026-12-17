"""Single-integer listener for deleted and imprecise Queue timestamps.

The listener receives one noisy natural number at a time. It has no
index, table, tape, origin, scale or error-bound input. The mode is
chosen once according to which clock the external reader supplies.
"""
from research.double_relay_bobbin_track.latch_strobe.double_relay_bobbin_track_latch_guard import compare
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import decode, terminal


def pack(exponent, date):
    """Encode the coarsened reference and its resolution in one integer."""
    return (2*(date >> exponent) + 1) << exponent


def reference(state):
    return (state - (state & -state)) >> 1


def measure(state, date):
    """Round to a multiple of eight quanta, as in Jitter.measure."""
    if state <= 0:
        raise ValueError("need a reference timestamp")
    quantum = state & -state
    rounded = (date + 4*quantum - reference(state)) & -(8*quantum)
    if rounded <= 0:
        raise ValueError("expected a positive rounded duration")
    return rounded


class Receiver:
    __slots__ = ("state", "strobe")

    def __init__(self, *, strobe=False):
        self.strobe = strobe
        self.state = 0

    def pulse(self, date):
        if date < 0:
            raise ValueError("expected a nonnegative timestamp")
        if not self.state:
            self.state = pack(282 if self.strobe else 281, date)
            return False
        gap = measure(self.state, date)
        rank = (gap & -gap).bit_length()-1
        if self.strobe:
            report, replace = compare(gap)
        else:
            word = decode(gap)
            replace = word is not None
            report = replace and terminal(word)
        if replace:
            self.state = pack(rank+(4 if self.strobe else 57), date)
        else:
            self.state = pack(rank-3, reference(self.state))
        return report


def reports(dates, *, strobe=False):
    """Yield each closing timestamp's index in the retained stream."""
    receiver = Receiver(strobe=strobe)
    for i, date in enumerate(dates):
        if receiver.pulse(date):
            yield i


def budget(rank, keep, i, *, strobe=False):
    """Maximum absolute error in the replay. The listener never sees it.

    Rank includes all common scale factors expressed as powers of two.
    For literal input that includes one more than the raw tape length.
    """
    if i < 2:
        return 1 << (282 if strobe else 281)
    lag, adjustment = (21, 2) if strobe else (20, 3)
    return 1 << (rank + 3*keep[max(0, i-lag)] - adjustment)


if __name__ == "__main__":
    from research.compass_queue.overview.compass_queue import header
    from research.compass.tally.compass_tally import Board
    from research.track.clock_repeat.track_clock_repeat import latch
    from research.track.origin.track_origin import dates
    from research.track.signal.track_signal import encode

    payload = "010"
    panel = Board(0, header(latch(payload))).P
    keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
    for word in ("00000", "00100"):
        rank = panel.bit_length()-1 + len(encode(word))+1
        raw = dates(payload, word, keep[-1])
        ideal = [date for j, date in enumerate(raw) if j in keep]
        noisy = [date + (-1)**i * budget(rank, keep, i, strobe=True)
                 for i, date in enumerate(ideal)]
        print(word, "noisy literal reports", tuple(reports(noisy, strobe=True)))
