"""One input bit and three successive writes on the same Rule 30 history."""
import argparse
from dataclasses import dataclass
from itertools import product

from research.general.lamp_loop.lamp_loop import date, require
from research.general.lamp_miss import lamp_miss as miss
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


FLIGHTS = ((1, 5, 25), (209, 5, 331), (3200, 2, 4514))
WRITES = tuple((t+site-launch, site) for t, launch, site in FLIGHTS)


@dataclass(frozen=True)
class Case:
    bits: tuple
    flips: tuple
    previous: tuple
    received: tuple
    gates: tuple
    starts: tuple
    report: str


def observed(a, probes, flips, backend):
    windows = sorted(probes)
    _, readings = orbits.sample(seed(23+8*a), windows, backend, flips=flips)
    return dict(zip(windows, readings))


def trial(a, b, c, d, backend="auto"):
    """Run the initial row once. Each flip follows sampling on its tick."""
    bits = (a, b, c, d)
    if any(v not in (0, 1) for v in bits):
        raise ValueError("expected four bits")
    flips = tuple(key for key, x, y in zip(WRITES, bits, bits[1:]) if x == y)
    probes = [(t+i, -6, 19) for t in (0, 208, 3184) for i in range(26)]
    probes += [(t, 5+t, j-(5+t)+1) for t, _, j in FLIGHTS]
    probes += [(t+i, j, 1) for t, j in WRITES for i in (-1, 0)]
    probes.append((39638, -1, 3))
    samples = observed(a, probes, flips, backend)
    previous = tuple(int(samples[t-1, j, 1]) for t, j in WRITES)
    received = tuple(int(samples[t, j, 1]) for t, j in WRITES)
    require(received == (1-a, 1-b, 1-c), 7712, "remote value before substitution")
    for t, _, j in FLIGHTS:
        require(samples[t, 5+t, j-4-t] == "1"+"0"*(j-5-t), t, "occupied destination")
    if not flips:
        require(previous == (1, 1-a, a), 7712, "previous values")
    starts, gates = [], []
    for t, v in zip((0, 208, 3184), bits):
        rows = [samples[t+i, -6, 19] for i in range(26)]
        if t != 3184:
            require(miss.socket(rows[1]) == 1 and int(rows[1][11]) == 1-v,
                    t+1, "input at site five")
        require(int(rows[9][9:11] != "11") == v, t+9, "NAND")
        next_start = miss.check(rows, 0, 1-v)
        date(rows, 9, next_start-9)
        starts.append(t+next_start)
        gates.append(rows[15][6:9])
    report = samples[39638, -1, 3]
    require(report == "11"+str(d), 39638, "terminal detector")
    return Case(bits, flips, previous, received, tuple(gates), tuple(starts), report)


def launch_checks(backend="auto"):
    """Flip only the sending cell on fresh copies of each prefix history."""
    for i, ((start, src, dst), (t, j)) in enumerate(zip(FLIGHTS, WRITES)):
        for prefix in product((0, 1), repeat=i+1):
            changes = [(k, site) for (k, site), v, w in zip(WRITES, prefix, prefix[1:])
                       if v == w]
            before = (start, src, 1)
            after = (t, j, 1)
            for change in (0, 1):
                flips = changes + ([(start, src)] if change else [])
                result = observed(prefix[0], (before, after), flips, backend)
                sent = int(result[before]) ^ change
                got = int(result[after])
                require(got == (sent ^ (i == 2)), t, "flight polarity")
                require(got == ((1-prefix[-1]) ^ change), t, "flight value")
                yield prefix, change, dst, sent, got


def tree(backend="auto"):
    return tuple(trial(*settings, backend=backend) for settings in product((0, 1), repeat=4))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("a b c d   Received   Gates         Next starts          Final  Edits")
    for case in tree(args.backend):
        print(*case.bits, " ", *case.received, "   ", *case.gates, "   ",
              case.starts, "   ", case.report, " ", case.flips)
    print("Launch tests", len(tuple(launch_checks(args.backend))))
