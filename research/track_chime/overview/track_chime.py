"""Four high Walker samples timed in ordinary Rule 30 ticks.

The moving Queue reader still selects the sample dates. The listeners
receive no low commands and do not advance a simulated Queue.
"""
from argparse import ArgumentParser

from research.track.clock.track_clock import clock
from research.track.signal.track_signal import encode


def delay(word):
    """Align the phase-only detector with at most 34 ticks of extra delay."""
    encode(word)  # Validate the binary alphabet.
    # 8**8 == 1 mod 35. X0 and X1 contribute 27 and 6, respectively.
    return (11 * (1 + 27 * word.count("0") + 6 * word.count("1"))) % 35


class Gaps:
    """Unaligned listener. A timer reset on each high and five states."""

    def __init__(self):
        self.timer = 0
        self.state = -1

    def wait(self, ticks=1):
        if ticks < 0:
            raise ValueError("negative time")
        self.timer = (self.timer + ticks) % 35

    def pulse(self):
        """Return true on the first report. Subsequent reports stay latched."""
        gap, self.timer = self.timer, 0
        if self.state == -1:
            self.state = 0
        elif self.state == 2 and gap == 32:
            self.state = 3
            return True
        elif self.state == 1 and gap == 3:
            self.state = 2
        elif self.state != 3:
            self.state = int(gap in (32, 17))
        return False

    @property
    def latched(self):
        return self.state == 3


def phase_step(state, phase):
    """No timer reset. A pulse at an absolute phase updates one of five states."""
    if state == 4:
        return 4
    if phase == 26:
        return 3 if state == 2 else 1
    if phase == 6:
        return 1
    if phase == 23:
        return state + 1 if state in (1, 3) else 0
    return 0


def listen(dates, *, offset=None):
    """Return the first matching pulse number, counted from zero, or None."""
    device = Gaps()
    state = 0
    last = None
    for i, t in enumerate(dates):
        if t < 0 or last is not None and t <= last:
            raise ValueError("expected strictly increasing nonnegative dates")
        if offset is None:
            device.wait(t if last is None else t - last)
            if device.pulse():
                return i
        else:
            state = phase_step(state, (t + offset) % 35)
            if state == 4:
                return i
        last = t
    return None


def highs(payload, word, commands=256):
    """External timing replay. Discard every low and the empty command."""
    for i, event in enumerate(clock(payload, word, commands)):
        if event.head == "1":
            yield i, event.read


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload")
    parser.add_argument("word")
    parser.add_argument("--commands", type=int, default=256)
    args = parser.parse_args()
    events = list(highs(args.payload, args.word, args.commands))
    dates = [t for _, t in events]
    print("Supplied high samples", len(events))
    for mode, offset in (("Gap", None), ("Phase", delay(args.word))):
        index = listen(dates, offset=offset)
        if index is None:
            print(mode, "quiet within the replay")
            continue
        block = events[index-3:index+1]
        print(mode, "latches at command", events[index][0])
        print("Commands", [i for i, _ in block])
        print("Gap residues", [(b-a) % 35 for (_, a), (_, b) in zip(block, block[1:])])
        print("Aligned phases", [(t+delay(args.word)) % 35 for _, t in block])


if __name__ == "__main__":
    main()
