"""Counter checkpoints, a delayed comparison, and one fixed Rule 30 alarm.

Program preparation uses a reference count of zero. Neither its preimage
nor the station is given the starting count. Only diagnostic() flips a
cell in flight.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview import compass
from research.general.traveling_nand.front import tick
from research.motor.landing import motor_landing as landing
from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Plan:
    commands: str
    q: int | None = None

    def __post_init__(self):
        binary(self.commands)
        if self.q is not None and self.q < 0:
            raise ValueError("negative comparison index")

    @property
    def depth(self):
        return 0 if self.q is None else 9*self.q+3

    @property
    def distance(self):
        return 8 if self.q is None else 1

    @property
    def wait(self):
        return 9 if self.q is None else 2020*self.q+670

    @property
    def write_time(self):
        return compass.TICKS*len(self.commands)

    @property
    def ticks(self):
        return self.write_time+self.wait+1

    @property
    def ray(self):
        return landing.anchor(self.ticks)

    @property
    def start(self):
        return self.ray+self.distance+compass.WIDTH*len(self.commands)

    @property
    def address(self):
        """Physical zero flag or equality test site at write_time."""
        return self.ray+self.write_time+self.distance+(202*self.depth-2 if self.depth else 3)


def grow(q):
    return Plan("0"*(9*q+2), q)


def source(c):
    if c < 0:
        raise ValueError("negative count")
    if not c:
        return bits(compass.LEFT, 31)
    prefix = "".join(str(compass.stock(i)) for i in range(202*max(c, 2)-5))
    if c == 1:
        prefix = prefix[:200]+"0"+prefix[201:]
    return prefix+bits(compass.RIGHT, 31)


def prelude(ray, clock):
    """Invert entire ray timelines with integer prefix XOR.

    For one ray, toggle times are the OR of its two upper neighbors.
    The final target fixes the initial bit by parity. Propagate that
    seed through the toggles to get the next boundary timeline.
    """
    n = len(clock)
    a, b = (int("".join(str((k >> j) & 1) for k in reversed(clock)), 2) for j in (0, 1))
    mask = (1 << n)-1
    shifts = [1 << i for i in range((n-1).bit_length())]
    target = strip(36-ray, ray-36)+bits(landing.mark(0), 37)
    out = bytearray(ray+1)
    for i in reversed(range(ray+1)):
        v = a | b
        seed = (target[i] == "1") ^ (v.bit_count() & 1)
        out[i] = 48+seed
        for shift in shifts:
            v ^= v << shift
        a, b = ((v << 1) ^ -seed) & mask, a
    return out.decode()


@lru_cache(maxsize=6)
def preparation(plan):
    reach = plan.start-plan.ray-1
    code = "".join(map(str, reversed(compass.program(plan.commands, reach))))
    x = int((code+source(0))[::-1], 2)
    clock = []
    for _ in range(plan.write_time):
        clock.append(x & 3)
        x = tick(x)
    clock.extend(compass.stock(1-plan.distance, u)+2*compass.stock(2-plan.distance, u)
                 for u in range(plan.wait+1))
    return prelude(plan.ray, clock)+code, bytes(clock)


def launch(plan, c):
    return Row(preparation(plan)[0]+source(c), 0, WEST_TAIL)


def checkpoints(plan, c):
    for k in range(len(plan.commands)+1):
        yield compass.TICKS*k, plan.start-compass.DRIFT*k, c
        if k < len(plan.commands):
            c = int(c == 0) if plan.commands[k] == "1" else c+int(c > 0)


def replay(plan, c, *, full=False, backend="auto"):
    """Check the actual counter, clock, comparison, write and station."""
    stages = list(checkpoints(plan, c))
    final = stages[-1][2]
    if final < plan.depth:
        raise ValueError("final count below comparison promise")
    accepted = int(final == plan.depth)
    row = launch(plan, c)
    checks = {}
    for k, (u, j, count) in enumerate(stages):
        if k < len(plan.commands):
            checks[u, j-1, 1] = str(1-int(plan.commands[k]))
        checks[u, j+3, 1] = str(int(count == 0))
        if count:
            gap = 202*count-5
            checks[u, j, gap+5] = "".join(str(compass.stock(i)) for i in range(gap))+"10001"
    checks[plan.write_time, plan.address, 1] = str((1-accepted) if plan.depth else accepted)
    if plan.depth:
        checks[plan.write_time, plan.ray+plan.write_time, 1] = "0"
    for u, word in enumerate(preparation(plan)[1][:-1]):
        checks[u, plan.ray+1+u, 2] = bits(word, 2)
    return landing.check(row, plan.ticks, plan.ray, accepted, samples=checks,
                         full=full, backend=backend)


def diagnostic(plan, c, *, full=False, backend="auto"):
    """Separately flip the generated threshold bit, after sampling it."""
    if not plan.depth or list(checkpoints(plan, c))[-1][2] <= plan.depth:
        raise ValueError("requires count strictly above a positive threshold")
    u, j = plan.ticks, plan.ray+plan.ticks
    checks = {(plan.write_time, plan.address, 1): "1",
              (u-1, j-1, 3): "100",
              (u, j-36, 38): bits(landing.mark(1), 38),
              (u+11, j-9, 1): "1"}
    through = u+220+65*((j-18)//19) if full else u+11
    windows = sorted([*checks, *((t, 0, 1) for t in range(through+1))])
    name, actual = orbits.sample(launch(plan, c), windows, backend,
                                 flip=(plan.write_time, plan.address))
    seen = dict(zip(windows, actual))
    for key, value in checks.items():
        assert seen[key] == value, (key, value, seen[key])
    signal = first("".join(seen[t, 0, 1] for t in range(through+1)))
    if full:
        assert signal is not None and signal >= u+11
    return landing.Result(name, u, j, 1, signal, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="?", default=0, type=int)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    board = grow(args.q)
    print("Input", board.start+200, "read", board.address, "at", board.write_time)
    for bit in (0, 1):
        print(bit, replay(board, bit+1, full=args.full))
    if args.edit:
        print("Diagnostic", diagnostic(board, 2, full=args.full))
