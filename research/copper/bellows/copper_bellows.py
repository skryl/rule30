"""Independent checks of stationary recurrence after the live Forte decision."""
from bisect import bisect_left

from research.copper.chant.copper_chant import PLATE, age
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row


def reports(bits):
    """Return the first tick of every positive 14-row observation."""
    return tuple(t for t, (u, v) in enumerate(zip(bits, bits[13:])) if u != v)


def replay(links, high, steps, tail="0", backend="auto"):
    """Evolve a short plate from contact through steps more downstream links."""
    if links < 0 or steps < 0 or high not in (0, 1):
        raise ValueError("expected nonnegative distances and a bit")
    row = Row(f"{PLATE | high << 31:032b}"[::-1], 41*links+1, wall(3), tail)
    due = 73+129*links
    last = due+170*steps+1
    probes = [(t, -1, 2) for t in range(last+1)]
    west = [(due+129*n-12+delta, -41*n, 1) for n in range(steps+1) for delta in (0, 13)]
    windows = sorted(probes+west)
    mode, values = sample(row, windows, backend)
    cells = dict(zip(windows, values))
    seen = reports([cells[k] for k in probes])
    if high:
        if seen[:1] != (due-12,):
            raise AssertionError(("first report", seen[:1], due))
        for n in range(steps+1):
            start = due+129*n-12
            pair = tuple(cells[west[2*n+j]] for j in (0, 1))
            if pair != ("1", "0"):
                raise AssertionError(("west", n, pair))
            index = bisect_left(seen, start)
            if index == len(seen) or seen[index] > start+41*n:
                raise AssertionError(("station", n, start, start+41*n))
    elif seen:
        raise AssertionError(("false report", seen[0]))
    return mode, due, seen


def slopes(payload, cycles=1):
    """Measure exact physical-age ratios from the literal CTS terminal seed."""
    program = latch(payload).program
    states = list(program.states("10000000", 40*cycles))
    dates = [age(i, tape) for i, (_, tape) in enumerate(states)]
    for k in range(cycles):
        if dates[40*(k+1)] != dates[40*k] << 40:
            raise AssertionError("terminal period")
    return tuple((i, (dates[i+1]//dates[i]).bit_length()-1)
                 for i, (_, tape) in enumerate(states[:-1]) if tape[0] == "1")


if __name__ == "__main__":
    print("High commands and exact doubling counts", slopes("101"))
    for bit in (0, 1):
        mode, due, seen = replay(4, bit, 128, "101")
        print(mode, "input", bit, "due", due, "reports", len(seen), "first", seen[:1])
