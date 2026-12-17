"""One saved strobe date, with an extra octal digit guarding refresh.

Numbers passed to pulse() are retained physical read dates. There is no
input for command indices, phase, losses, the tag table, or the raw tape.
"""
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import strobe_record, terminal


def compare(duration):
    """Return (report, refresh) for the measured interval."""
    if duration <= 0:
        raise ValueError("expected a positive interval")
    odd = duration // (duration & -duration)
    candidate = strobe_record(odd)
    if candidate is None:
        return False, False
    if terminal(candidate):
        return True, True
    factor = 2 if odd % 64 in (35, 43, 59) else 8
    extra = ((-factor*odd - 4) >> 60) & 7
    return False, extra != 2


class Guard:
    """Hold one unbounded timestamp. Each pulse returns a single decision."""

    def __init__(self):
        self.held = None

    def pulse(self, date):
        if date < 0:
            raise ValueError("expected nonnegative dates")
        if self.held is None:
            self.held = date
            return False
        report, refresh = compare(date-self.held)
        if refresh:
            self.held = date
        return report


def reports(dates):
    receiver = Guard()
    for i, date in enumerate(dates):
        if receiver.pulse(date):
            yield i


if __name__ == "__main__":
    from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
    from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import reports as baseline

    readings = [p.read for p in clock("010", "0", 99)][1:]
    print("Start one command into the repeating state")
    print("60-bit reports", tuple(baseline(readings, strobe=True)))
    print("63-bit reports", tuple(reports(readings)))
    for word in ("00000", "00100"):
        keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
        readings = [p.read for i, p in enumerate(clock("010", word, keep[-1])) if i in keep]
        print(word, "sparse reports", tuple(reports(readings)))
