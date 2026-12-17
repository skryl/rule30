"""One fixed site, one four-bit pattern, two occurrences 33 ticks apart."""
from research.coupler.nand.coupler_nand import key
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import plate, wall
from research.general.rule30.rule30 import Row

WORD = f"{0x36842D6C1:037b}"[::-1]


def observe(bits):
    """Stop at the first pair of 1000 starts separated by 33 ticks."""
    history = 0
    mask = 0xF | 0xF << 33
    want = 1 | 1 << 33
    for t, digit in enumerate(bits):
        history = (history >> 1) | (int(digit) << 36)
        if t >= 36 and history & mask == want:
            return t
    return None


def mounted(k, a, b, backend="auto"):
    """The actual unshifted terminal region on the Duo input family."""
    _, ref = plate(k, 1, backend)
    data = f"{key(a, b):031b}"[::-1] + ref.data[31:]
    return Row(data, 1, wall(2))


def reports(row, through, backend="auto", *, flip=None):
    """Finite comparison. The column monitor gets one bit per tick."""
    mode, bits = sample(row, [(t, 0, 1) for t in range(through+1)], backend, flip=flip)
    sparse = observe(bits)
    _, full = first(row, WORD, through, backend, site=0, vertical=True, flip=flip)
    return mode, sparse, full
