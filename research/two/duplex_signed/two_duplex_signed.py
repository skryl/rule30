"""A live X test selects INC Y or DECJZ Y on a common signed bank."""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.double_tape.alarm.double_tape_alarm import PATTERN, STATION, finish, mount, src
from research.double_tape.cascade.double_tape_cascade import digits, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.duplex.two_duplex import GATES, code, load, width


def words(x, y, k, l, policy):
    """Policy entries specify credit on X success, then on X empty."""
    if policy not in ((0, 0), (0, 1), (1, 0), (1, 1)):
        raise ValueError("expected two Boolean policy entries")
    half, d = divmod(y, 2)
    if y < 0 or half+d >= 4**l:
        raise ValueError("invalid Y or not enough room for carry")
    yield from map(word, digits(x, k))
    yield GATES[8 + policy[0] + 2*policy[1]]
    yield GATES[2 if d else 13]
    yield from map(word, digits(code(half, d, l), l))


class Trace(NamedTuple):
    inputs: tuple[int, int]
    outputs: tuple[int, int]
    x_empty: int
    report: int
    credit: int
    high_command: int
    y_failed: int
    hits: tuple[int, ...]


@dataclass(frozen=True)
class Machine:
    row: Row
    k: int
    l: int

    @property
    def n(self):
        return self.k+2+self.l

    @property
    def origin(self):
        return 200+finish(self.n)

    @property
    def handoff(self):
        return 8*self.k, self.origin-8*self.k

    @property
    def deadline(self):
        return finish(self.n)-8

    def replay(self, *, flip=False, extra=0, backend="python"):
        """Read actual absolute-site windows and every alarm tick in one orbit."""
        if extra < 0:
            raise ValueError("negative observation extension")
        windows = {}
        for i in range(self.n+1):
            t = 8*i
            windows[i] = (t, self.origin-t-16, 24)
        for t in range(self.deadline+extra+1):
            windows["alarm", t] = (t, STATION, len(PATTERN))
        keys = sorted(windows, key=lambda k: windows[k][0])
        _, values = sample(self.row, (windows[k] for k in keys), backend,
                           flip=self.handoff if flip else None)
        raw = dict(zip(keys, values, strict=True))
        hits = tuple(t for t in range(self.deadline+extra+1) if raw["alarm", t] == PATTERN)
        for i in range(self.n+1):
            assert raw[i][17] == "1"

        def amount(start, size, closing):
            offset = 16 if closing else 0
            out = 0
            for i in range(size):
                r = raw[start+i+int(closing)]
                out |= (int(r[offset+6])+2*int(r[offset+3])) << (2*i)
            return out

        p = self.k+1
        x = amount(0, self.k, False)
        d = int(raw[p][1])
        y = d+2*code(amount(p+1, self.l, False), d, self.l)
        before = int(raw[self.k][16])
        report, credit = int(raw[p][20]), int(raw[p][16])
        low, high = int(raw[p+1][20]), int(raw[p+1][16])
        failed = int(raw[self.n][16])
        a = 0 if before else amount(0, self.k, True)
        b = 0 if failed else low+2*code(amount(p+1, self.l, True), 1-low, self.l)
        return Trace((x, y), (a, b), before, report, credit, high, failed, hits)


def install(x, y, policy=(0, 1), *, enable=1):
    k, l = width(x), width(y)
    n = k+2+l
    bits = load(tuple(words(x, y, k, l, policy)), enable)
    signal = Row(f"{bits:0{16*n+2}b}"[::-1], src(n))
    return Machine(mount(signal, src(n), n), k, l)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--policy", choices=("00", "01", "10", "11"), default="01",
                        help="INC flags for nonzero X and zero X, respectively")
    parser.add_argument("--flip", action="store_true")
    a = parser.parse_args()
    machine = install(a.x, a.y, tuple(map(int, a.policy)))
    t, site = machine.handoff
    v = machine.replay(flip=a.flip)
    print(f"X answer at tick {t}, site {site}, value {v.x_empty} before any flip")
    print(f"tick {t+8}, report {v.report}, Y credit {v.credit}")
    print(f"tick {8*machine.n}, {v.inputs} -> {v.outputs}, failed Y debit {v.y_failed}")
    print(f"stationary detector through tick {machine.deadline}, hits {v.hits}")
