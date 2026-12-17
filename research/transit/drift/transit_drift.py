"""Check the finite witnesses for single-bit alarms on moving paths."""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row


BINARY = Program(("1",))
QUEUE_INPUTS = ("1", "11", "1000", "10000", "10001")
RING_INPUTS = ("", "0", "1", "01")


@dataclass(frozen=True)
class Coverage:
    first_site: int
    last_site: int
    first_zero: int
    first_one: int


def silent():
    """Check both source conventions independently of Rule 30."""
    for word in QUEUE_INPUTS:
        if "1" not in word:
            raise AssertionError("Queue tape could empty")
    for word in RING_INPUTS:
        seen = set()
        for phase, tape in ring.PILOT.states(word, 7):
            if phase == 2 and tape.startswith("1"):
                raise AssertionError("unexpected pilot mark")
            if not tape or (phase, tape) in seen:
                break
            seen.add((phase, tape))
        else:
            raise AssertionError("missing pilot cycle")


def interior(rows, start, end, bound, backend="auto"):
    """Exhaust all unit-speed walks directly in ordinary coordinates."""
    lo, hi = start-bound, end+bound
    windows = [(t, lo, hi-lo+1) for t in range(bound+1)]
    replay = [sample(row, windows, backend)[1] for row in rows]
    deadlines = []
    for target in "01":
        paths = set(range(start, end+1))
        for tick in range(bound+1):
            if tick:
                paths = {j+i for j in paths for i in (-1, 0, 1)}
            paths = {j for j in paths if all(x[tick][j-lo] != target for x in replay)}
            if not paths:
                deadlines.append(tick)
                break
        else:
            raise AssertionError(("surviving path", target, paths))
    return Coverage(start, end, *deadlines)


def queue_edge(backend="auto", chunk=8192):
    """Retain rays -44 through 3 of the header at all three phases."""
    if chunk <= 0:
        raise ValueError("chunk must be positive")
    row, time = Row("1111"), 0
    states = {}
    used = "python"
    for word in QUEUE_INPUTS[2:]:
        stamp = 64*queue.launch(0, word)+1
        while time < stamp:
            interval = min(stamp-time, chunk)
            if backend == "python" or (backend == "auto" and not EXE.is_file()):
                packed = int("".join(str(row[j]) for j in range(3, -45, -1)), 2)
                bits = f"{evolve(packed, interval):048b}"[::-1]
            else:
                used, (bits,) = sample(row, [(interval, interval-44, 48)], backend)
            row, time = Row(bits, -44), time+interval
        states[word] = int(row.data[::-1], 2)
    a, b, c = states.values()
    if (a ^ b) != 1 or (b ^ c).bit_length() != 2:
        raise AssertionError("missing adjacent rightmost differences")
    return used, states


def ring_edge(backend="auto", ticks=128):
    """Replay both Ring comparisons at every tick, including between strobes."""
    if ticks < 1:
        raise ValueError("need a positive duration")
    data = {}
    for word in ("", "0", "01"):
        stamp = ring.P*ring.launch(0, word)+1
        bits = ring.move(ring.raw(ring.BASE, 16), 16, stamp)
        data[word] = []
        samples = {}
        for t in range(ticks):
            pair = f"{bits & 3:02b}"[::-1]
            data[word].append(pair)
            samples[stamp+t, -16, 2] = pair
            bits = ring.move(bits, 16, 1)
        used = ring.verify(ring.BASE, samples, 16, backend)
    for t in range(ticks):
        if data[""][t][1] == data["0"][t][1] or data["0"][t][0] == data["01"][t][0]:
            raise AssertionError(("missing Ring difference", t))
    return used, ticks


def replay(backend="auto"):
    silent()
    binary = interior([queue.encode(BINARY, w, backend) for w in QUEUE_INPUTS[:2]],
                      -898, -45, 10, backend)
    hexagonal = interior([ring.encode(w, backend) for w in RING_INPUTS[1:3]],
                         -834, -17, 8, backend)
    used, _ = queue_edge(backend)
    other, ticks = ring_edge(backend)
    if other != used:
        raise AssertionError("inconsistent backends")
    return used, binary, hexagonal, ticks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    used, binary, hexagonal, ticks = replay(parser.parse_args().backend)
    print("backend", used)
    print("Queue", binary, "differences on rays -44 and -43")
    print("Ring", hexagonal, "differences on rays -16 and -15 for", ticks, "ticks")
