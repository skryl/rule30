"""One fixed, continuously observed Rule 30 column reports a held gate result."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.march.vault.march_vault import GATES, HOLD, LOAD, inputs, western
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RELEASE = (0x3543e54, 0x4a6, 0x38102)


def install(x, y, f, n=0, m=0):
    """The gate, delays and release are independent of both literal data bits."""
    if n < 0 or m < 0 or not 0 <= f < 16:
        raise ValueError("invalid delay or truth table")
    data = inputs(x, y)
    program = [LOAD] + [HOLD]*n + [GATES[f]] + [HOLD]*m + [RELEASE]
    width = 845*len(program)
    start = 1001*len(program)+17-width
    return Row(western(program, width)+data, start,
               "".join(bit(start+234-j) for j in range(143)), "0")


def report(n=0, m=0):
    """Predicted time of the first pulse in the true branch, for tests only."""
    return 2002*(n+m+3)+47


def observe(row, through, backend="auto"):
    """Read site zero on every tick in [0, through]. None means no hit yet."""
    name, bits = sample(row, ((t, 0, 1) for t in range(through+1)), backend)
    first = "".join(bits).find("010")
    return name, None if first < 0 else first+2
