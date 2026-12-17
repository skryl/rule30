"""Independent small Current installations and translated station traces."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def yard(data):
    header = "1"+binary(data)+"100"
    high = "".join(str(int(a) ^ (int(b) | int(c)))
                   for a, b, c in zip(header, header[1:], header[2:]))
    return Row("0"+high, -1, "".join(bit(65-i) for i in range(143)))


def install(data, boot, backend="auto"):
    """Build the finite Current patch from an ordinary unshifted run."""
    if boot < 0:
        raise ValueError("negative boot age")
    start = -39*boot-20
    span = 40*boot+len(data)+22
    _, cells = sample(yard(data), [(boot, start, span)], backend)
    return Row(cells[0], 0, "".join(bit(46-i) for i in range(143)))


def compare(data, boot, delay, length, positions, backend="auto"):
    """Run both finite installations from their respective time-zero rows."""
    if not (delay > 0 and length > 0 and positions and min(positions) >= 0):
        raise ValueError("need positive delay, duration and eastern sites")
    edge = 40*(boot+delay)+len(data)+21
    columns = [edge+i for i in positions]

    def traces(age, shift):
        x = install(data, age, backend)
        probes = [(t, s-39*shift, 1) for t in range(length+shift) for s in columns]
        _, raw = sample(x, probes, backend)
        return ["".join(raw[i::len(columns)]) for i in range(len(columns))]

    return list(zip(traces(boot, delay), traces(boot+delay, 0)))
