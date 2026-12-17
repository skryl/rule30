"""A 48-state high-only listener for recurrent losses.

One tick per step. wait() skips quiet ticks without changing the count of
delivered pulses still covered by the current four-interval window.
"""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs


class Listener:
    def __init__(self, *, literal=False):
        self.delta = 3 if literal else 5
        self.age = 7
        self.arm = 0

    @property
    def index(self):
        return 8*self.arm+self.age

    @property
    def alarm(self):
        return self.arm == 5

    def wait(self, ticks):
        if ticks < 0:
            raise ValueError("negative silence")
        if self.age != 7:
            self.age = (self.age+ticks) % 7

    def step(self, pulse):
        if pulse:
            if not self.alarm:
                if self.age == self.delta:
                    self.arm = 5 if self.arm else 4
                else:
                    self.arm = max(0, self.arm-1)
            self.age = 1
        else:
            self.wait(1)
        return self.alarm


def arms(dates, *, literal=False):
    """One post-pulse value per retained high. Five is the permanent alarm."""
    receiver = Listener(literal=literal)
    next_tick = 0
    for t in dates:
        receiver.wait(t-next_tick)
        receiver.step(True)
        yield receiver.arm
        next_tick = t+1


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--literal", action="store_true")
    args = ap.parse_args()
    for word in ("0", "00000000001"):
        # Lose every ninth high, starting at the first member of pair 2.
        dates = highs("001", word, 1600, literal=args.literal)
        received = (t for i, t in enumerate(dates) if i % 9 != 6)
        values = list(arms(received, literal=args.literal))
        print(word, "armed", "".join(map(str, values)), "latched", values[-1] == 5)


if __name__ == "__main__":
    main()
