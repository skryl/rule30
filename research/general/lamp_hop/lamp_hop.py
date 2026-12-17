"""Three successive returns from newly occupied sites on one Quick orbit."""
import argparse
from dataclasses import dataclass
from itertools import product

from research.general.lamp_miss import lamp_miss as miss
from research.general.lamp_loop.lamp_loop import date, require
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


@dataclass(frozen=True)
class Trip:
    start: int
    distance: int
    finish: int
    value: int
    answer: int

    @property
    def relay(self):
        return self.start + self.distance

    @property
    def site(self):
        return 5 + self.distance

    @property
    def gate(self):
        return self.finish - self.finish % 8 + 15


TRIPS = (
    Trip(9, 48, 277, 1, 1),
    Trip(277, 389, 2289, 1, 1),
    Trip(2289, 2288, 14769, 1, 0),
)


@dataclass(frozen=True)
class Trial:
    launch: int
    received: int
    stored: int
    returned: int
    next_start: int
    flips: tuple


def compare(trip, launch, stored, backend="auto"):
    """Initialize the same empty input. Only two individual cells may be changed."""
    t, f, j, r = trip.start, trip.finish, trip.site, trip.relay
    require(j > 2+t and t < r < f, t, "order or fresh address")
    received = int(launch == trip.value)
    flips = (((t, 5),) if launch != trip.value else ()) + (((r, j),) if stored != received else ())
    base = f - f % 8
    probes = [(t-1, -6, 19), (t, -6, 19), (t, 2+t, j-(2+t)+1),
              (r-1, j, 1), (r, j, 1)]
    probes.extend((base+k, -6, 19) for k in range(26))
    samples = orbits.sample(seed(3), probes, backend, flips=flips)[1]
    before, source, blank, old, sent = samples[:5]
    rows = samples[5:]
    require(miss.socket(source) == t % 8 and int(source[11]) == trip.value,
            t, "source command")
    require(before[11] != source[11], t, "no change at source")
    require(blank == "1" + "0"*(j-2-t), t, "address was in use")
    require(old == "0" and int(sent) == received, r, "outgoing signal")
    actual = rows[f % 8]
    require(miss.socket(actual) == f % 8, f, "receiver closed")
    value = int(actual[11])
    require(value == int(stored == trip.answer), f, "returned command")
    if not flips:
        require(rows[f % 8-1][11] != actual[11], f, "no change on return")
    next_start = miss.check(rows, 0, value)
    date(rows, 9, next_start-9)
    return Trial(launch, received, stored, value, base+next_start, flips)


def replay(trip, backend="auto"):
    """Four full physical histories. The next trip always uses the unedited one."""
    results = tuple(compare(trip, a, b, backend) for a, b in product((0, 1), repeat=2))
    require(sum(not r.flips for r in results) == 1, trip.start, "unedited trajectory")
    return results


def chain(backend="auto"):
    for a, b in zip(TRIPS, TRIPS[1:]):
        require((a.finish, a.answer) == (b.start, b.value), b.start, "unmatched commands")
    return tuple(replay(trip, backend) for trip in TRIPS)


def test_front(trip):
    """Independent check of the rightmost difference at every outward tick."""
    x = 3
    for k in range(trip.start):
        x = (2*x | int(k % 8 != 7)) ^ (x | x >> 1)
    y = x ^ 16
    for n in range(trip.distance+1):
        require((x ^ y).bit_length() == 5+n, trip.start+n, "outgoing edge")
        clock = int((trip.start+n) % 8 != 7)
        x = (2*x | clock) ^ (x | x >> 1)
        y = (2*y | clock) ^ (y | y >> 1)


def separate(backend="auto"):
    """Why the four comparisons for different trips cannot just be combined."""
    readings = orbits.sample(seed(3), [(t, -6, 19) for t in (277, 2289)],
                              backend, flip=(9, 5))[1]
    return tuple(miss.socket(row) for row in readings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for trip, cases in zip(TRIPS, chain(args.backend)):
        test_front(trip)
        print(f"Launch {trip.start}, site {trip.site} at {trip.relay}, return {trip.finish}")
        print("Start  Received  Stored  Return  Gate word  Next start  Edits")
        for case in cases:
            print(f"{case.launch:5}  {case.received:8}  {case.stored:6}  {case.returned:6}"
                  f"        00{1-case.returned}  {case.next_start:10}  {case.flips}")
    print("Acceptance phases after changing only the first command", separate(args.backend))
