"""A three-state detector on one actual Rule 30 site per ordinary tick.

The path is supplied by the program and absolute time. The detector itself
receives only the raw bit. Positions are relative to a right-moving frame.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode
from research.general.rule30.rule30 import Program, binary
from research.track_pair_read.overview.track_pair_read_serial import panel, proposal
from research.track_quorum.fast.track_quorum_fast import block, deadline, label, ray


@dataclass
class Detector:
    """States 0, 1, 2 are idle, armed, pending respectively."""

    state: int = 0

    def read(self, bit: bool) -> bool:
        hit = self.state == 2 and not bit
        self.state = (0, 1, 2, 1, 0, 0)[2*self.state+bit]
        return hit


def packet(program, strobe):
    """The first four offsets of one P-tick block."""
    high = len(panel(program).header)-1
    low = high+1
    if strobe % 3 == 1:
        return (ray(program, strobe), high, low, high)
    entry = block(program, label(strobe))
    if entry is not None and strobe == entry.first:
        return (high, low, high, high)
    if entry is not None and strobe == entry.last:
        return (low, low, low, low)
    return (low, high, low, high)


def position(program, tick):
    """One absolute address, independent of the input tape and every reading."""
    if tick < 0:
        raise ValueError("negative tick")
    q = panel(program)
    strobe, i = divmod(tick, q.P)
    offset = packet(program, strobe)[i] if i < 4 else len(q.header)-i % 2
    return tick+offset


def replay(program, row, stop):
    """Run every ordinary tick. The right edge is a real computed cell."""
    if stop <= 0:
        raise ValueError("empty horizon")
    q = panel(program)
    right = len(q.header)-1
    if row.left != "0" or row.right != "0" or row.start+len(row.data)-1 > right:
        raise ValueError("expected a blank exterior and a bounded eastern edge")
    packets = [packet(program, t) for t in range((stop+q.P-1)//q.P)]
    left = min(right, min(min(x) for x in packets))
    # Include the first blank site as an evolved cell for all filler readings.
    mask = (1 << (right+2-left))-1
    x = int("".join(str(row[i]) for i in range(left, right+2)), 2)
    detector = Detector()
    for t, entry in enumerate(packets):
        for i in range(min(q.P, stop-q.P*t)):
            offset = entry[i] if i < 4 else right+1-i % 2
            bit = bool((x >> (right+1-offset)) & 1)
            yield bit, detector.read(bit)
            x = (x ^ ((x << 1) | (x << 2))) & mask


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rules", default="0")
    p.add_argument("--word", default="1")
    p.add_argument("--steps", type=int, default=2)
    a = p.parse_args()
    prog = Program(tuple(a.rules.split(",")))
    row = encode(prog, binary(a.word), "python")
    period = panel(prog).P
    stop = period*deadline(a.steps)
    answer = next((i for i, (_, hit) in enumerate(replay(prog, row, stop)) if hit), None)
    if answer is None:
        print(f"No report before tick {stop}. The queue needs more than {a.steps} steps.")
    else:
        print(f"First report at ordinary tick {answer} after reading site {position(prog, answer)}.")
        print(f"Deletion word {proposal(label(answer//period))!r}.")


if __name__ == "__main__":
    main()
