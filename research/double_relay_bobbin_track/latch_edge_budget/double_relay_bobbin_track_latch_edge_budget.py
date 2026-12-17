"""A finite external listener allowing k missing Duo highs.

One step is one elapsed tick. For large dates, wait() skips any run
of quiet ticks by exactly the same finite-state transition.
"""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import highs


class Listener:
    def __init__(self, k, *, literal=False):
        if k < 0:
            raise ValueError("negative deletion budget")
        self.limit = k+1
        self.delta = 3 if literal else 5
        self.age = 7
        self.score = 0

    @property
    def index(self):
        return 8*self.score+self.age

    @property
    def alarm(self):
        return self.score == self.limit

    def wait(self, ticks):
        if ticks < 0:
            raise ValueError("negative silence")
        if self.age != 7:
            self.age = (self.age+ticks) % 7

    def step(self, pulse):
        if pulse:
            if self.age == self.delta:
                self.score = min(self.limit, self.score+1)
            self.age = 1
        else:
            self.wait(1)
        return self.alarm


def scores(dates, k, *, literal=False):
    """One post-pulse score per delivered high. The alarm begins at k+1."""
    receiver = Listener(k, literal=literal)
    next_tick = 0
    for t in dates:
        receiver.wait(t-next_tick)
        receiver.step(True)
        yield receiver.score
        next_tick = t+1


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--literal", action="store_true")
    ap.add_argument("--budget", type=int, default=2)
    opts = ap.parse_args()
    k = opts.budget
    for w in ("0", "00000000001"):
        missing = {4*j+2 if w == "0" else 23+15*j for j in range(k)}
        dates = highs("001", w, max(640, 484*(k+1)), literal=opts.literal)
        received = (t for i, t in enumerate(dates) if i not in missing)
        result = tuple(scores(received, k, literal=opts.literal))
        print(w, "dropped indices", sorted(missing), "final score", result[-1],
              "latched", result[-1] == k+1)


if __name__ == "__main__":
    main()
