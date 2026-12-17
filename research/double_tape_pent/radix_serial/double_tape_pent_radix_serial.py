"""Two causal input ticks at one Rule 30 site on the alternating tag orbit."""
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import RAW, WIDTH, install, tape
from research.double_tape_pent.radix_clock.double_tape_pent_radix_clock import COLUMN, PERIOD, PHASE, SITES, WRITE, alarms, program
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS


PORT = -252
PLAN = ("01", "")
PAIRS = ("00", "01", "10", "11")


class Trace(NamedTuple):
    tick: int
    pending: str
    before: str
    entered: str
    packet: int
    station: int
    gaps: tuple[int, ...]
    pulses: tuple[int, ...]
    column: str


def replay(n=0, pair="01", *, steps=8, backend="auto"):
    """Change the specified generated 01 as it is read. Number occurrences from zero."""
    if type(n) is not int or n < 0 or type(steps) is not int or steps <= 2*n+2:
        raise ValueError("include at least one more step after the chosen occurrence")
    if pair not in PAIRS:
        raise ValueError("expected a binary pair")
    loops = program(PLAN, steps)
    row = install(tape(loops, backend), PHASE["1"])
    epoch = (2*n+1)*PERIOD
    tick = epoch+550
    flips = [(tick+i, PORT) for i in range(2) if pair[i] != "01"[i]]
    windows = [(t, COLUMN, 1) for t in range(PERIOD*steps)]
    probes = [(epoch+WRITE, SITES[0], 4), (tick, PORT, 1), (tick+1, PORT, 1),
              (tick+22, -266, 8), (epoch+PERIOD, -2, 41)]
    windows.extend(probes)
    windows.sort()
    readings = sample(row, windows, backend, flips=flips)[1]
    column = "".join(value for (_, site, _), value in zip(windows, readings)
                     if site == COLUMN)
    strip, a, b, packet, station = (value for (_, site, _), value in zip(windows, readings)
                                    if site != COLUMN)
    entered = "".join(str(int(value) ^ ((tick+i, PORT) in flips))
                      for i, value in enumerate((a, b)))
    q = next(i for i in range(5) if packed(station[:WIDTH[i]]) == RAW[i])
    return Trace(tick, strip[0]+strip[3], a+b, entered, PACKETS.index(packed(packet)), q,
                 *alarms(column, 2*PERIOD), column)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--occurrence", type=int, default=0)
    parser.add_argument("--steps", type=int, default=8)
    args = parser.parse_args()
    for pair in PAIRS:
        result = replay(args.occurrence, pair, steps=args.steps)
        print(result._replace(column=f"{len(result.column)} ticks"))
