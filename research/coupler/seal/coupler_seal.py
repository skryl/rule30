"""Returning input records and one fixed-column history per experiment."""

from research.coupler.afterimage.coupler_afterimage import install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


LEADER = "0010000000000001000000001000000001000000001000000000"


def raw(program):
    return LEADER+"".join("00100000" if b == "0" else "00010000"
                           for b in binary(program))+"0000"


def unseal(data, size):
    return data[:size-1]+data[size:size+1]


def trace(data, boot, wake, duration, backend="auto"):
    """Use a small boot age independently of the literal payload."""
    if wake < 0 or duration <= 0:
        raise ValueError("need nonnegative wake and positive duration")
    x = install(data, boot, backend)
    site = 40*boot+len(data)+21+wake
    _, cells = sample(x, [(j, site, 1) for j in range(wake+duration)], backend)
    return "".join(cells)
