"""Recover each retained interval and its opening bit from noisy dates.

The listener saves one coarsened date with embedded precision plus 69
bits for joining consecutive durations. Thinning and errors are external
to the listener. Its only input after initialization is one timestamp.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_strobe.double_relay_bobbin_track_latch_guard import compare
from research.double_relay_bobbin_track.latch_jitter.double_relay_bobbin_track_latch_jitter import measure, pack
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import decode, terminal


def valuation(n):
    if n <= 0:
        raise ValueError("expected a positive integer")
    return (n & -n).bit_length()-1


def nibble(duration):
    """Four bits of the odd part of any retained strobe duration."""
    return (duration >> (valuation(duration)+3)) & 15


def high(n):
    return n == 1 or (n & 7) >= 4


def append(memory, old, new, duration):
    """Return the 69-bit carry code before deciding on replacement."""
    if not memory:
        rank = valuation(duration)
        distance = new+2-rank
        half = duration >> (rank+1)
    else:
        half, distance = divmod(memory-1, 66)
        distance += new-old
        if distance < 65:
            half += duration >> (new+2-distance+1)
    return 1 + min(distance, 65) + 66*(half & ((1 << 62)-1))


def odd(memory):
    """An active record recovers the low 63 bits of an odd part."""
    return 2*((memory-1)//66)+1


@dataclass(frozen=True)
class Sample:
    duration: int
    head: bool | None
    consecutive: bool | None
    previous_spacing: int | None
    reported: bool


class Listener:
    __slots__ = ("strobe", "register", "memory")

    def __init__(self, *, strobe=True):
        self.strobe = strobe
        self.register = 0
        self.memory = 0

    def pulse(self, date):
        """Return None at the first date, then one result per interval."""
        if date < 0:
            raise ValueError("expected a nonnegative timestamp")
        if not self.register:
            self.register = pack(281+self.strobe, date)
            return None
        duration = measure(self.register, date)
        head = consecutive = None
        new = valuation(duration)
        if self.strobe:
            n = nibble(duration)
            head, consecutive = high(n), n < 2
            if not head:
                new -= 2
        old = valuation(self.register)
        if new < old+3:
            raise ValueError("duration has insufficient precision")
        previous = None if old == 281+self.strobe else (new-old)//3
        record = append(self.memory, old, new, duration)
        reduced = odd(record)
        if self.strobe:
            report, refresh = compare(reduced)
        else:
            word = decode(reduced)
            refresh = word is not None
            report = refresh and terminal(word)
        self.memory = 0 if refresh else record
        self.register = pack(new, date)
        return Sample(duration, head, consecutive, previous, report)


def reports(dates, *, strobe=True):
    """Closing indices in the retained stream, starting at zero."""
    listener = Listener(strobe=strobe)
    for i, t in enumerate(dates):
        sample = listener.pulse(t)
        if sample is not None and sample.reported:
            yield i


def budget(rank, keep, i, *, strobe=True):
    """Error bound in the replay, including all common scale factors."""
    return 1 << ((281 if i < 2 else rank + 3*keep[i-2]) + strobe)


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
        retained = (t for i, t in enumerate(raw) if i in keep)
        listener = Listener()
        samples = []
        for i, t in enumerate(retained):
            event = listener.pulse(t + (-1)**i*budget(rank, keep, i))
            if event is not None:
                samples.append(event)
        print(word, "opening bits", "".join(str(int(s.head)) for s in samples))
        print("recovered command spacings", [s.previous_spacing for s in samples[1:]])
        print("reports", tuple(i for i, s in enumerate(samples, 1) if s.reported))
