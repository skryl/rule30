"""Replay the public windows on small seeds in the right-moving frame.

A ray of depth s is the physical site t-s at time t. The only omitted
material lies strictly west of all observations and edits. The frame
update at a given ray uses that ray and its two eastern neighbors.
"""
from dataclasses import dataclass

from research.compass.tally.compass_tally import evolve


@dataclass(frozen=True)
class Window:
    q: int
    distance: int
    copy: int = 1
    public: int = 0

    def __post_init__(self):
        if self.q < 2 or min(self.distance, self.copy) < 0 or self.public not in (0, 1):
            raise ValueError("need q >= 2, nonnegative distance and copy, and a bit")

    @property
    def width(self):
        return 4 * self.q + 2 * self.distance + 6

    @property
    def lag(self):
        return 2 * self.q + 2

    @property
    def date(self):
        return 1 + self.q * (self.public + (self.copy << self.width))

    @property
    def receiver(self):
        return self.date - self.lag - self.distance

    @property
    def deadline(self):
        return self.distance + 2 * self.q


def edited(window, *, seed=1, events=()):
    """Advance through independent (time, depth, action) interventions.

    seed has bit zero at the initial left edge and higher bits east.
    All events affect one trajectory and must precede or coincide with
    the observed window. Actions are 'clear' and 'flip'.
    """
    if seed <= 0:
        raise ValueError("need a positive seed")
    w = window.width
    x = seed << w
    t = 0
    for u, s, action in events:
        if not (t <= u <= window.date and 0 <= s <= w):
            raise ValueError("event outside the simulated cone or out of order")
        x = evolve(x, u-t)
        t = u
        pin = 1 << (w-s)
        if action == "clear":
            x &= ~pin
        elif action == "flip":
            x ^= pin
        else:
            raise ValueError("unknown action")
    return evolve(x, window.date-t)


def observe(window, x):
    """Report moving words and the two fixed columns through the late edge."""
    bars, columns = [], []
    for j in range(window.deadline+3):
        if j <= window.distance:
            center = window.width-window.lag-2*j
            bars.append(f"{(x >> (center-1)) & 15:04b}"[::-1])
        station = window.width-window.lag-window.distance-j
        columns.append(((x >> (station-1)) & 1, (x >> station) & 1))
        x = evolve(x, 1)
    return bars, columns


def heard(window, columns):
    """Did either column go high strictly before the ordinary idle edge?"""
    return any(a or b for a, b in columns[:window.deadline])


if __name__ == "__main__":
    idle = Window(2, 1)
    for events in ((), ((3, 3, "clear"),), ((3, 3, "clear"), (15, 5, "clear"))):
        words, pair = observe(idle, edited(idle, events=events))
        print(idle.date, idle.receiver, events, words, pair, heard(idle, pair))
