"""Sparse replay. The same cable and periodic Toll controls serve every input."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta.pitch.penta_pitch import Pitch
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll.station.penta_toll_station import ADDR, header, pin
from research.penta.triad.penta_triad import alert, base, toggle
from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS


@cache
def bulb(mode, i):
    """The actual 8-tick Rule 30 value at the pin for this packet and header."""
    word = (PACKETS[ADDR[mode][i]] << 19) | header(mode, pin(mode, i))[0]
    return (_evolve(word, 8) >> 10) & 1


def preload(machine, pc, x, y):
    tokens = base(encode(pc, x, y))
    n = machine.R*len(tokens)
    slots = tuple(n + machine.R*i + machine.pos[a] for i, a in enumerate(tokens))
    return n, slots


def spread(machine, n, j):
    """Translate an original Pitch slot, preserving the child offset."""
    if j < n:
        return n+j
    k, h = divmod(j-n, machine.D)
    return machine.R + machine.D*spread(machine, n, k) + h


class Scan(NamedTuple):
    arrivals: tuple
    tokens: tuple
    carry: bool
    pulses: tuple
    alarms: tuple


def replay(machine, pc, x, y, generations):
    """Skip the identity intervals. Compute the next slots only from raw taps."""
    n, active = preload(machine, pc, x, y)
    q = False
    for _ in range(generations):
        pulses, hits, tokens = [], [], []
        for j in active:
            a = machine.label[j % machine.R]
            tokens.append(a)
            i = 2*int(q)+1
            k = machine.D*j
            if alert(machine.p, a) and ADDR["report"][i] == 2:
                hits.append(PERIOD*k+ANCHOR)
            for h in machine.mask[a]:
                mode = {2: "high", 4: "low"}[h % 5]
                if bulb(mode, i):
                    pulses.append(k+h)
            q ^= toggle(machine.p, a)
        yield Scan(active, tuple(tokens), q, tuple(pulses), tuple(hits))
        active = tuple(machine.R+k for k in pulses)
        assert all(j >= 2*n for j in active)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    a = parser.parse_args()
    m = Pitch(TRANSFER)
    n, slots = preload(m, 0, a.x, 0)
    print("fixed D", m.D, "fixed delay", m.R, "N", n, "preload", slots)
    for i, s in enumerate(replay(m, 0, a.x, 0, 5*a.x+7)):
        first = s.alarms[0] if s.alarms else "-"
        print(i, "arrivals", len(s.arrivals), "returns", len(s.pulses),
              "alarms", len(s.alarms), "first", first)


if __name__ == "__main__":
    main()
