"""Passive launch decoding and terminal-band checks for Queue histories."""

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import tap
from research.compass.tally.compass_tally import evolve
from research.forward_loom.stride.forward_loom_stride import interpret
from research.general.orbits.orbits import cone
from research.general.sparse_tag.sparse_tag import PROGRAM


def launch_read(value, size):
    """Read a valid launch rank. Do not infer that it was a physical launch."""
    if value <= 0 or size <= 0:
        raise ValueError("expected a positive launch and table size")
    address = (value & -value).bit_length()-1
    if address % 3:
        raise ValueError("not a symbol boundary")
    count = address//3
    z = (value >> address)-1
    bits = []
    while z:
        z, digit = divmod(z, 8)
        if digit not in (4, 6):
            raise ValueError("bad queue digit")
        bits.append("1" if digit == 6 else "0")
    return count, count % size, "".join(bits)


def decode(m, n, bit, tick):
    """From the already recovered visit to the source record at a launch."""
    if min(m, n, tick) < 0 or bit not in (0, 1):
        raise ValueError("invalid visit")
    from research.general.sparse_tag.sparse_tag import write
    word = write(("E" if bit else "D")+"U"*(m+1)+"D"+"U"*n+"E")
    period = interpret(len(word), m, bit) << 28
    return launch_read(launch(0, word) + tick//period, len(PROGRAM.rules))


def reference(origin, j, epoch):
    """Sample inwards from the last one through tap j. Use small clocks only."""
    lo = tap(origin, j)
    base = int(cone(origin.row, lo, origin.right)[::-1], 2)
    return bin(evolve(base, epoch % (origin.period << (j+1))))[2:]
