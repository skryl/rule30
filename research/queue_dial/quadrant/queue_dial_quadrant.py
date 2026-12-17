"""Launch-synchronized angular retries on one running queue."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import sample
from research.queue_dial.bearing.queue_dial_bearing import calibrate, initial
from research.general.rule30.rule30 import Program


def grow(a):
    return 1001*a*(1+8*a)


@dataclass(frozen=True)
class Schedule:
    """All fields obtained from the initial row and a rank, without the current tape."""
    n: int
    ray: int
    bias: int
    period: int
    unit: int
    first: int

    @property
    def spacing(self):
        return 143*8*self.unit

    def wait(self, k):
        return self.unit*(3+2*self.bias+8*k)

    def delay(self, m):
        return self.wait(self.first)+m*self.spacing


def plan(row, n):
    p, i, bias = calibrate(row, n)
    unit = p << (3*n)
    goal = (54-i)*118 % 143
    start = 1+unit*(3+2*bias+8*200)
    k = 200+(goal-start)*pow(8*unit, -1, 143) % 143
    return Schedule(n, i, bias, p, unit, k)


def replay(program, w, n, full=False, backend="auto"):
    """Use direct full dates or strip complete periods to keep native runs short."""
    row = initial(program, w)
    s = plan(row, n)
    tape = w
    for j in range(n+1):
        old = tape
        tape = old[1:]+(program.rules[j % len(program.rules)] if old[0] == "1" else "")
    start = 1+s.period*grow(launch(3*n, old))
    end = 1+s.period*grow(launch(3*n+3, tape))
    if start % 143 != 1 or end % 143 != 1:
        raise AssertionError("bad command phase")
    front = start+s.wait(0)
    times = [start+s.delay(m) for m in range(1 << (3*n))]
    if not start < front < times[0] <= times[-1] < end:
        raise AssertionError("retry crossed a command")
    if any((38+s.ray+40*t) % 143 != 92 for t in times):
        raise AssertionError("bad angle")
    # The moving suffix at and east of this ray has period 4*unit after tick 1.
    # Only the leading idle periods are dropped. All inter-contact gaps are literal.
    skip = 0 if full else ((front-1)//(4*s.unit))*(4*s.unit)
    windows = [(t-skip, s.ray+t-skip, 1) for t in [front, *times]]
    mode, values = sample(row, windows, backend)
    if values != [old[0]]*len(windows):
        raise AssertionError("head voltage")
    _, changed = sample(row, windows, backend, flip=windows[0][:2])
    if changed[0] != old[0] or any(v == old[0] for v in changed[1:]):
        raise AssertionError("early intervention")
    return mode, int(old[0]), start, end, times, skip


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="full initial light cone for command zero")
    options = parser.parse_args()
    for w in ("0", "1"):
        print(w, *replay(Program(("",)), w, 0, options.full))
    print("generated", *replay(Program(("1",)), "1", 1))
