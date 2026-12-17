"""Recover full raw tapes from Queue clock readings, without a table.

One timestamp suffices at the literal epoch. For an unknown epoch, try
two dates or let TapeReader accumulate intervals up to its first lock.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.latch_adjacent.double_relay_bobbin_track_latch_adjacent import Listener, high, nibble, valuation
from research.double_relay_bobbin_track.latch_jitter.double_relay_bobbin_track_latch_jitter import measure, pack


def parse(number):
    """Read the low-first octal body. Reject malformed nonzero digits."""
    if number < 0:
        return None
    result = []
    while number:
        number, digit = divmod(number, 8)
        if digit not in (4, 6):
            return None
        result.append("1" if digit == 6 else "0")
    return "".join(result)


def unpack(signal):
    """The literal signal, with the time origin already subtracted."""
    odd = signal >> valuation(signal)
    factor = 2 if odd % 64 in (21, 29) else 8
    return parse(factor*odd-4)


def single(date):
    """Absolute literal clock. No exponent or tape length is needed."""
    return unpack(date-1)


def capture(date, *, origin=1, precision=282):
    """One noisy date, with a known or estimated origin."""
    return unpack(measure(pack(precision, origin), date))


def payment(duration, *, strobe=True):
    odd = duration >> valuation(duration)
    if not strobe:
        return odd+1
    return (2 if high(nibble(duration)) else 8)*odd+4


def invert(number):
    """Read the negative octal digits up to two consecutive vacant places."""
    if number < 0:
        raise ValueError("expected a natural number")
    result = []
    while number % 64:
        digit = (-number) & 7
        if digit not in (4, 6):
            return None
        result.append("1" if digit == 6 else "0")
        number = (number+digit) >> 3
    return "".join(result)


@dataclass(frozen=True)
class Snapshot:
    earlier: str
    spacing: int
    later: str


def advance(earlier, duration, *, strobe=True):
    """Follow any positive command distance from a known earlier tape."""
    total = payment(duration, strobe=strobe)+body(earlier)
    spacing = (valuation(total)-strobe)//3
    if spacing < 1:
        return None
    later = parse((total >> (3*spacing))-(4 if strobe else 1))
    return Snapshot(earlier, spacing, later) if later else None


def inspect(duration, *, strobe=True):
    """Two genuine readings. None means a longer interval is needed."""
    earlier = invert(payment(duration, strobe=strobe))
    if not earlier:
        return None
    return advance(earlier, duration, strobe=strobe)


def pair(x, y, *, precision=282):
    return inspect(measure(pack(precision, x), y))


def establish(x, y, *, precision=282):
    """Calibrate the unknown origin for later single-date readings."""
    gap = measure(pack(precision, x), y)
    result = inspect(gap)
    if result is None:
        return None
    exponent = valuation(gap)-(1 if high(nibble(gap)) else 3)
    return max(0, x-((body(result.earlier)+4) << exponent))


class TapeReader:
    """Restart the tape search independently of the clock adaptation."""

    def __init__(self, *, strobe=True):
        self.clock = Listener(strobe=strobe)
        self.restart()

    def restart(self):
        """Start the next search at the latest retained date."""
        self.elapsed = 0
        self.current = None

    def pulse(self, date):
        event = self.clock.pulse(date)
        if event is None:
            return None
        if self.current is None:
            self.elapsed += event.duration
            result = inspect(self.elapsed, strobe=self.clock.strobe)
            if result is None:
                return None
            self.elapsed = 0
        else:
            result = advance(self.current, event.duration, strobe=self.clock.strobe)
            if result is None:
                raise ValueError("inconsistent successor")
        self.current = result.later
        return result


if __name__ == "__main__":
    from research.track.origin.track_origin import dates

    payload, word = "010", "00000"
    epoch = (1 << 540)+789
    error = 1 << 282
    kept = (201, 204, 222, 287, 2049)
    ideal = [t for k, t in enumerate(dates(payload, word, kept[-1])) if k in kept]
    noisy = [epoch+(t << 137)+(-1)**i*error for i, t in enumerate(ideal)]
    print("literal tape at start", single(ideal[0]))
    print("short pair", pair(*noisy[:2]))
    print("long pair", pair(noisy[0], noisy[2]))
    origin = establish(noisy[0], noisy[2])
    print("isolated final tape", capture(noisy[-1], origin=origin))
    reader = TapeReader()
    for t in noisy:
        event = reader.pulse(t)
        if event is not None:
            print("spacing", event.spacing, "later tape", event.later)
