"""Finite checks for the binary elapsed register and the physical carry gate.

The real arithmetic period is huge. The binary-register checks instantiate
the generic returning-strip theorem on a much shorter period-two stock.
"""
from research.double_tape.overview.double_tape import _natural
from research.double_tape.geometric.double_tape_geometric import PERIOD
from research.double_tape.socket_add.double_tape_socket_add import scale
from research.general.packets.relay import evolve
from research.two.five_arrival.two_five_arrival import size


def dimensions(w, k, n):
    """Period, Compass slots, and the proved bound on the timing prefix."""
    _natural(w, k, n)
    period = PERIOD*scale(w)
    return period, size(scale(w)*n), 19+16*w+2*period*(1+2**k)


def gate_certificate():
    # Arbitrary sites 179..183 followed by the nineteen known rays.
    # Exhaust the seven remaining sites in all twelve-tick cones to 185.
    word = 912783 & 131071
    for low in range(32):
        base = low | (word << 5)
        z = evolve(base, 12) & 127
        for high in range(128):
            assert evolve(base | (high << 24), 12) & 127 == z


def taps(period, bits):
    """Rightmost changes below ray zero and the physical binary codebook."""
    _natural(period, bits)
    if not period or period % 2 or not bits:
        raise ValueError("use a positive even period and at least one ray")
    gap = 2*period
    cells = gap+1+2*period*2**(bits-1)
    # Origin at bit cells. Lower region blank apart from the extra one.
    top = "01"*(period*2**bits+1)
    row = 1 << (cells-gap-1) | int(top[::-1], 2) << cells
    mask = (1 << cells)-1
    shifts = []
    for i in range(bits):
        t = period*2**i
        diff = (row ^ evolve(row, t)) & mask
        shifts.append(diff.bit_length()-1)
    samples = []
    for _ in range(2**bits):
        samples.append(sum(((row >> s) & 1) << i for i, s in enumerate(shifts)))
        row = evolve(row, period)
    return tuple(s-cells for s in shifts), tuple(samples)


def collision(distance, q, carry, below=0, above=0):
    """Return the measured gate and the two target readings on an odd gap."""
    _natural(distance, below, above)
    if not distance or q not in (0, 1) or carry not in (0, 1):
        raise ValueError("expected a positive separation and two bits")
    # Timing bit at position 1. The other signal is guarded from above.
    word = (below & 1) | (q << 1) | ((carry | 2 | (above << 2)) << (distance+1))
    start = evolve(word, (distance-1)//2)
    if distance % 2:
        end = evolve(start, 2)
        return 1 ^ ((start ^ end) & 1), start & 1, end & 1
    end = evolve(start, 1)
    assert (end >> 2) & 1
    return (end >> 1) & 1, None, None
