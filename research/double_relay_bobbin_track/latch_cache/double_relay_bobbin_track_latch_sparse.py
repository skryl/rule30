"""Recover a tape prefix from any two sufficiently separated Queue launches.

Only retained dates from the external Walker enter the receiver.
It stores a single timestamp, which can be arbitrarily large.
"""
from collections import deque

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock


def decode(gap):
    """Return the earlier tape's first twenty symbols, or None if too close.

    On authentic data, None means fewer than twenty commands separate
    the retained launches. A shorter non-None result is the entire tape.
    """
    if gap <= 0:
        raise ValueError("expected a positive interval")
    odd = gap // (gap & -gap)
    return _record((-odd-1) % (1 << 60))


def _record(digits):
    bits = []
    while digits:
        digits, digit = divmod(digits, 8)
        if digit not in (4, 6):
            return None
        bits.append("1" if digit == 6 else "0")
    return "".join(bits)


def strobe_record(odd):
    """Strobe.predicts and Strobe.decoded, at least 20 commands apart.

    For an ongoing tape, G = odd part of the read-date difference.
    Its residue determines which factor removes the head-dependent shift.
    """
    if odd <= 0 or odd % 2 == 0:
        raise ValueError("expected a positive odd part")
    high = odd % 64 in (35, 43, 59)
    factor = 2 if high else 8
    return _record((-4-factor*odd) % (1 << 60))


def strobe_hit(gap):
    """Strobe.exact_hit on one positive measured read-date difference."""
    if gap <= 0:
        raise ValueError("expected a positive interval")
    word = strobe_record(gap // (gap & -gap))
    return word is not None and terminal(word)


def strobe_reports(dates):
    """Strobe.report windows on read dates. Yield the closing pulse index."""
    recent = deque(maxlen=20)
    for i, date in enumerate(dates):
        if date < 0 or recent and date <= recent[-1]:
            raise ValueError("expected increasing nonnegative read dates")
        if i >= 20:
            if strobe_hit(date-recent[0]):
                yield i
        recent.append(date)


def terminal(word):
    return len(word) < 20 and word.count("1") == 1


class Receiver:
    """Retain the last successful opening, ignoring launches too close to it."""

    def __init__(self, *, strobe=False):
        self.base = None
        self.strobe = strobe

    def pulse(self, date):
        if date < 0:
            raise ValueError("expected a nonnegative timestamp")
        if self.base is None:
            self.base = date
            return False
        gap = date-self.base
        if gap <= 0:
            raise ValueError("expected a positive interval")
        word = strobe_record(gap // (gap & -gap)) if self.strobe else decode(gap)
        if word is None:
            return False
        self.base = date
        return terminal(word)


def reports(dates, *, strobe=False):
    """Indices in the retained stream, counting the first timestamp as zero."""
    reader = Receiver(strobe=strobe)
    for i, date in enumerate(dates):
        if reader.pulse(date):
            yield i


if __name__ == "__main__":
    # These indices are used only to simulate losses. The reader receives
    # timestamps without indices, phase bits, clock rate or head information.
    retained = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
    for word in ("00000", "00100"):
        dates = [p.launch for i, p in enumerate(clock("010", word, retained[-1]))
                 if i in retained]
        print(word, "reports at retained indices", tuple(reports(dates)))
        print("221 to 2049", decode(dates[-1]-dates[8]))
        reads = (p.read for i, p in enumerate(clock("010", word, 1600)) if i % 37 == 0)
        print(word, "read reports every 37th retained", tuple(strobe_reports(reads)))
        reads = (p.read for i, p in enumerate(clock("010", word, retained[-1])) if i in retained)
        print(word, "cached read reports", tuple(reports(reads, strobe=True)))
