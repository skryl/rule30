"""One literal site per Boolean pin on the payload-137 Latch.

The marker is an early prediction, independent of the later moving
command dates. Replay computes every site in each sampled light cone.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import EAST, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row, binary
from research.track.clock_repeat.track_clock_repeat import latch

PAYLOAD = "0"*68+"1"+"0"*68
OFF = strip(28, 548)
ON = OFF[:210]+"1"+OFF[211:]
GUARD = strip(28, 109)+bits(EAST, 32)+"000"
TRAILER = header(latch(PAYLOAD))+"1"


def scale(n):
    if n < 0:
        raise ValueError("expected a nonnegative number of symbols")
    return 1 << (9864*n+3190).bit_length()


@dataclass(frozen=True)
class Tape:
    """Full literal input in sparse form, without header or trailer."""
    prefix: str
    later: int
    width: int

    def sparse(self):
        return 0, self.width, tuple(i for i, x in enumerate(self.prefix) if x == "1")+(self.later,)

    def install(self, through=None):
        """Full row by default. An optional right limit trims the unobserved suffix."""
        end = self.width if through is None else min(self.width, max(0, through-27))
        digits = self.prefix[:end]
        if end > self.later:
            digits += "0"*(self.later-len(digits))+"1"
        digits += "0"*(end-len(digits))
        return Row("1001"+digits+(TRAILER if end == self.width else ""), 24,
                   left=strip(24-137, 137)[::-1])


def tape(word):
    n = len(binary(word))
    r = scale(n)
    s = (n+5-r%3)%3
    stations = "".join(ON if c == "1" else OFF for c in word)
    prefix = stations+GUARD+"0010"*s
    later = len(prefix)+4*(274*r-2982-9864*n-138*s)+2
    width = later+3+4*(273*r-70)
    if width != 2188*r-12059-38908*n-548*s or width%12 != 9:
        raise AssertionError("literal width")
    return Tape(prefix, later, width)


def sweep(p, width, highs):
    """Exact sparse sweep for a word with sorted positions of all ones."""
    keep = (x for x in highs if x%2 == p)
    cells = tuple((x+p*(137+274*i))//2 for i, x in enumerate(keep))
    return p ^ (width%2), (width+1)//2+p*137*len(cells), cells


def terminal(word):
    state = tape(word).sparse()
    seen = set()
    while state not in seen:
        if state[1] == 1:
            return True
        seen.add(state)
        state = sweep(*state)
    return False


def replay(word, backend="auto"):
    """Run Rule 30 on the entire cone of the raw probes and stationary trace."""
    k = len(word)-len(word.lstrip("0"))
    pin = 238+548*k
    deadline = 52+65*((pin-4)//19)
    windows = [(t, 0, 1) for t in range(deadline+1)]
    probes = [(0, 28+548*i, 548) for i in range(len(word))]
    if k < len(word):
        probes.append((4, pin-1, 4))
    order = sorted(windows+probes)
    east = max(t+x+width-1 for t, x, width in order)
    engine, values = sample(tape(word).install(east), order, backend)
    cells = dict(zip(order, values))
    if [cells[p] for p in probes[:len(word)]] != [ON if c == "1" else OFF for c in word]:
        raise AssertionError("contact block")
    trace = "".join(cells[p] for p in windows)
    t = first(trace)
    if terminal(word):
        if cells[4, pin-1, 4] != bits(8, 4) or t is None or t < pin:
            raise AssertionError("missing or early report")
    elif trace != "".join(strip(-25*i, 1) for i in range(deadline+1)):
        raise AssertionError("station departed from the quiet plate")
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("words", nargs="*", default=["0000", "1000", "0100", "0011", "0001", "1111"])
    for word in cli.parse_args().words:
        u = tape(word)
        p, w, highs = sweep(*sweep(*u.sparse()))
        print(word, "input width", u.width, "sweep two", w, "sentinel", highs[-1],
              "engine and completion", replay(word))
