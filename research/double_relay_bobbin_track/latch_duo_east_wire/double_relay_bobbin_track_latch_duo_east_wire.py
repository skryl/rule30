"""Compressed arithmetic for literal Duo westbound retries.

The real schedule uses the Walker clock. No tap, orientation or head
is consulted when choosing the western readout. The module also has a
small stand-alone single-seed replay for the physical front mechanism.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.tally.compass_tally import evolve
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import PITCH, windows


@dataclass(frozen=True)
class Wait:
    """Seven times the least retry is coefficient * 2**width - low."""
    width: int
    low: int
    coefficient: int

    @classmethod
    def cancel(cls, width, amount):
        if min(width, amount) < 0:
            raise ValueError("negative precision or amount")
        low = amount if amount.bit_length() <= width else amount % (1 << width)
        c = low*pow(2, -width, 7) % 7
        return cls(width, low, c if c or low == 0 else 7)

    def mod(self, m):
        if m <= 0:
            raise ValueError("need a positive modulus")
        return ((self.coefficient*pow(2, self.width, 7*m)-self.low) % (7*m))//7


@dataclass(frozen=True)
class Wire:
    """Receiver of one command. Distance is measured from the western front."""
    unit: int
    tick: int
    distance: int

    def __post_init__(self):
        if self.unit <= 0 or self.tick <= 0 or self.distance < 0:
            raise ValueError("need positive unit and tick and nonnegative distance")

    @property
    def lag(self):
        return 4*self.unit+2

    @property
    def width(self):
        return 2*self.lag+2*self.distance+2

    @property
    def base(self):
        return Wait.cancel(self.width, (self.tick-1)//(4*self.unit))

    def select(self, budget, start, phase):
        """Find the unique slot in [start, start+143) for this phase."""
        if budget < self.width or start < 0:
            raise ValueError("invalid retry allocation")
        change = 28*self.unit*pow(2, budget, PITCH)
        launch = self.tick+28*self.unit*self.base.mod(PITCH)+change*start
        at_start = 38+40*launch-self.lag+38*self.distance
        s = (phase-at_start)*pow(40*change, -1, PITCH) % PITCH
        return Window(self, budget, start+s)


@dataclass(frozen=True)
class Window:
    """Store an exact retry as a small expression, even for immense delays."""
    wire: Wire
    budget: int
    slot: int

    def retry_mod(self, m):
        return (self.wire.base.mod(m)+pow(2, self.budget, m)*self.slot) % m

    def launch_mod(self, m):
        return (self.wire.tick+28*self.wire.unit*self.retry_mod(m)) % m

    def post_mod(self, m):
        return (self.launch_mod(m)-self.wire.lag-self.wire.distance) % m

    def arrival_mod(self, m):
        """Scheduled sample at the fast arrival time, even on a low."""
        return (self.launch_mod(m)+self.wire.distance) % m

    def phase(self):
        return (38+self.post_mod(PITCH)+39*self.arrival_mod(PITCH)) % PITCH


def schedule(commands, distance, wants):
    """Yield each source clock entry and its ordered, phase-aligned copies."""
    budget = 0
    for c in commands:
        routes = [Wire(c.unit, c.tick, distance(c.index, j)) for j in range(c.copies)]
        budget = max(budget, max((w.width+1 for w in routes), default=0))
        yield c, tuple(w.select(budget, c.start(j), wants(c.index, j))
                       for j, w in enumerate(routes))


def trials(steps):
    """Show the modulo-seven public dates, at a common flight length."""
    records = windows("001", "0"*11, steps, lambda _: 2)
    for c, copies in schedule(records, lambda i, j: 7, lambda i, j: i+13*j):
        if c.head == "1":
            yield c.index, tuple((w.arrival_mod(7), w.phase()) for w in copies)


def front(bit, distance=1, flip=False):
    """Direct single-cell seed exercise on a unit clock, separate from Duo.

    The bit selects the two test dates 9 and 11. Evolve one Rule 30 row,
    clipped only in the moving frame to the right of the leftmost ray
    needed for the last sample. Return a spatial bar and a temporal trace.
    """
    if bit not in (0, 1) or not 0 <= distance <= 2:
        raise ValueError("use a bit and distance 0 through 2 for direct replay")
    w = Wire(1, 9+2*bit, distance)
    k = w.base.mod(1 << w.width)
    t = w.tick+28*k
    # Bit zero represents site s-width after s ticks.
    x = evolve(1 << w.width, t)
    a = w.width-w.lag
    bar = tuple((x >> (a-1+i)) & 1 for i in range(4))
    if flip:
        x ^= 1 << a
    trace = []
    for j in range(distance+7):
        trace.append(x >> (a-distance-j) & 1)
        x = evolve(x, 1)
    return t, bar, tuple(trace)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--steps", type=int, default=48)
    args = ap.parse_args()
    for bit in range(2):
        print("single seed", bit, front(bit))
    print("Duo (rank, copies of (date mod 7, phase))")
    for result in trials(args.steps):
        print(result)
