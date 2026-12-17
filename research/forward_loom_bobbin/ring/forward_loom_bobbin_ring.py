"""Follow the common writer to its next generated selector in Bobbin.

Each input bit has two banks of fixed-width slots. There is no pulse
count, gate answer or table of future responses in the installer.
"""

from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, Y
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import W, sweep
from research.general.rule30.rule30 import binary

PORT = 7943, 7964, 7931, 7903
WRITER = 8075, 8005, 7947, 7910
WIDTH = 17485


def frame(pair):
    """The two operands control disjoint positions before and after the drum."""
    a, b = binary(pair)
    blank = "00000"
    left = (blank if a == "1" else Y)*1094 + (blank if b == "1" else Y)*361
    right = (Y if a == "1" else blank)*1094 + (Y if b == "1" else blank)*361
    return left + W[0] + W[3] + W[2] + W[1] + right


def seed(bits):
    z = binary(bits)
    if len(z) % 2:
        raise ValueError("expected pairs of bits")
    return "".join(frame(z[i:i+2]) for i in range(0, len(z), 2)) + W[0]+W[3]+W[2]


class Reading(NamedTuple):
    tick: int
    stage: int
    selectors: str
    # Position of each writer's last high, relative to the next page's start.
    arrivals: tuple[int, ...]
    phases: tuple[int, ...]
    renewed: str


def follow(q, t, n, stage, erase=None):
    """Run one sweep, recording the actual tail site at each append.

    An edit clears one high selector at its pop. The Reading reports
    selectors before the edit. The regular timetable applies only
    until the next page after that intervention.
    """
    if erase is not None and not 0 <= erase < n:
        raise ValueError("expected a cell index")
    arrivals = []
    bits = []
    end = t + len(q)
    for i in range(len(q)):
        bit = q.popleft()
        cell, offset = divmod(i, WIDTH)
        if cell < n and offset == PORT[stage]:
            bits.append(bit)
            if cell == erase:
                if bit != "1":
                    raise ValueError("expected a high selector")
                bit = "0"
        if bit == "1":
            data = TABLE[t % 5]
            if cell < n and offset == WRITER[stage]:
                # Current raw queue starts at command t+1 after this pop.
                arrivals.append(t+1+len(q)+data.rindex("1")-end)
            q.extend(data)
        t += 1
    if len(arrivals) != n:
        raise ValueError("missing common writer")
    fresh = "".join(q)
    ports = "".join(fresh[j*WIDTH+PORT[(stage+1) % 4]] for j in range(n))
    return Reading(end, stage, "".join(bits), tuple(arrivals),
                   tuple((end+d) % 5 for d in arrivals), ports)


def rows(bits, sweeps=4, erase=None):
    """Report generated links. Optionally suppress a high on the final sweep."""
    z = binary(bits)
    if sweeps < 0 or (erase is not None and sweeps == 0):
        raise ValueError("expected nonnegative sweeps and a valid edit")
    q = deque(seed(z))
    t = sweep(q, 0)
    for k in range(sweeps):
        row = follow(q, t, len(z)//2, (k+1) % 4, erase if k+1 == sweeps else None)
        yield row
        t = row.tick


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00011011")
    parser.add_argument("--sweeps", type=int, default=4)
    parser.add_argument("--erase", type=int)
    args = parser.parse_args()
    for reading in rows(args.bits, args.sweeps, args.erase):
        print(reading)
