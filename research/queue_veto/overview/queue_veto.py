"""Clock-aligned aliases on a productive queue.

Compute full-program timings arithmetically. For direct Rule 30 checks,
use the same deletion law on the small empty-header panel.
"""
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.siren.compass_siren import encode, target
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row

LIVE = "00100"
TABLE = Target(Program(("1", "0", LIVE, "", "")), 4)
PERIOD = Board(0, header(target(TABLE).program)).P


def pair(m, lo=0):
    """Find two positions of phase zero with equal gain modulo m."""
    if m < 1 or lo < 0:
        raise ValueError("positive clock and nonnegative lower bound required")
    seen = {}
    for n in range(lo, lo+m+1):
        gain = 2 * pow(4096, 15+5*n, m) % m
        if gain in seen:
            r = seen[gain]
            s = n-r-1
            prefix = "01000"*3 + "00000"*r
            gap = "1000" + "00000"*s
            return prefix+"1"+gap+"00100", prefix+"0"+gap+"10100"
        seen[gain] = n
    raise AssertionError("missing duplicate residue")


@dataclass(frozen=True)
class Clash:
    quiet: str
    loud: str
    delay: int
    pin: int
    quiet_start: int
    loud_start: int
    unit: int


def witness(m, lo=0):
    quiet, loud = pair(m, lo)
    pin = 12*(len(quiet)+4)
    delay = PERIOD*(body(encode(loud))-body(encode(quiet)))

    def start(word, head):
        rank = launch(pin, head+"000"+encode(LIVE))
        return PERIOD*(rank-launch(0, encode(word)))

    return Clash(quiet, loud, delay, pin, start(quiet, "0"), start(loud, "1"), PERIOD << pin)


def deletion(backend="auto", veto=False):
    """Directly replay both pops of 00 and 10 with one surviving bit.

    Optionally flip the same translated cell on both trajectories at
    deletion completion. Such a diagnostic edit preserves the alias.
    """
    panel = Board(0)
    rows = []
    for head, offset in (("0", 2*panel.P), ("1", 0)):
        age = panel.P*launch(0, head+"0")+1
        _, (word,) = sample(Row(panel.header), [(age, -age, 2*age+2)], backend)
        # Cover the whole support at each observation plus a margin.
        windows = []
        for k in (0, panel.P-1, panel.P, panel.P+1, 2*panel.P):
            t = offset+k
            left = -2*(age+t)-1
            windows.append((t, left+t, 4-left))
        t = offset+panel.P
        edit = (t, t-2) if veto else None
        mode, samples = sample(Row(word, -2*age), windows, backend, flip=edit)
        rows.append(samples)
    if rows[0] != rows[1]:
        raise AssertionError("moving panels diverged")
    return mode, rows[0]


if __name__ == "__main__":
    clash = witness(533)
    print("533 phases,", len(clash.quiet), "source bits, address", clash.pin)
    print("delay bit length", clash.delay.bit_length())
    print("empty-header panel replay", deletion()[0])
