"""Check the stationary five-state register at one unclocked Rule 30 site."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape_pent.overview.double_tape_pent import install, table, tape
from research.double_tape_pent.beat.double_tape_pent_beat import FIRST, SITE, column, starts
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed

PERIOD = 6566
PULSE = 1253
REPORT = 1260


@lru_cache(maxsize=32)
def certificate(mapping):
    """Return the two integers for PeriodTest.tested and any premature starts.

    Read ten extra ticks to include all words straddling the loading boundary.
    The kernel checks these integers independently when a map is certified.
    """
    data = table(mapping).load()
    bits = column(install(data, 0), 1127)
    return packed(data[-1651:]), packed(bits[:1118]), tuple(t for t in starts(bits) if t < 1118)


def changes(bits, passes=1):
    """Compare a column with its own past, reporting the later tick."""
    if type(passes) is not int or passes < 1:
        raise ValueError("expected a positive period in passes")
    lag = PERIOD*passes
    return [t for t in range(lag, len(bits)) if bits[t] != bits[t-lag]]


@dataclass(frozen=True)
class Trace:
    bits: str

    def alarms(self):
        """Completions of the temporal word. This test needs no phase."""
        return [t+len(FIRST)-1 for t in starts(self.bits)]

    def zeros(self):
        """A separate clocked cross-check for any ten-turn maps."""
        return [bit == "1" for bit in self.bits[PULSE::PERIOD]]


def trace(maps, count, state, *, flip=None, backend="auto"):
    """Simulate a finite prefix of an endlessly repeated list of maps."""
    if type(count) is not int or count < 1 or not maps:
        raise ValueError("expected a nonempty program and positive pass count")
    if type(state) is not int or state not in range(5):
        raise ValueError("invalid station label")
    loops = tuple(map(table, maps))
    # Include another pass to supply the 533 cells just beyond the last seam.
    lower = tape([loops[i % len(loops)] for i in range(count+1)], backend)
    row = install(lower, state)
    windows = ((t, SITE, 1) for t in range(PERIOD*count))
    return Trace("".join(sample(row, windows, backend, flip=flip)[1]))


if __name__ == "__main__":
    # Swap 0 and 1, keeping the other labels unchanged.
    maps = [(1, 0, 2, 3, 4)]
    for state in (1, 2):
        r = trace(maps, 4, state)
        print("start", state, "zero flags", r.zeros(), "changed samples", changes(r.bits))
