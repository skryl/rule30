"""Clocked and autonomous replays of the periodic Ferry breach.

All samples are taken from directly evolved Rule 30 light cones.
The Penta date conversion is separate from this receiver.
"""
from dataclasses import dataclass

CYCLE = 0xfed54093f9141e321fa8a47c3d75e4
MARK = 158  # 01111001000, lowest site first


def stock(i):
    return (CYCLE >> ((-2-i) % 120)) & 1


def _seed(left, right):
    phase = sum(stock(left+i) << i for i in range(120))
    copies = (right-left+120)//120
    return phase * (((1 << (120*copies))-1) // ((1 << 120)-1))


def delay(q, t):
    """Retiming of a supplied Penta head date. Its quotient reveals the head."""
    if q < 1 or t < 1:
        raise ValueError("need positive quantum and date")
    return 440*t*t + 220*((t-1)//q+1)


def calls(clock):
    """Convert a sequence of (quantum, headDate) to ordered requests."""
    previous = 0
    for q, t in clock:
        if q < 1 or t <= previous or (t-1) % q:
            raise ValueError("head dates must increase on their respective clocks")
        yield delay(q, t)
        previous = t


@dataclass(frozen=True)
class Trace:
    marks: tuple
    gaps: tuple
    beats: tuple
    cleared: tuple


def replay(end, *, at=-60, requests=(), defect=None, interfere=False):
    """Compare two adjacent cells to their spatial and temporal copies.

    If defect=k, remove the high at 120*k-1 at initialization. Each request
    at a multiple of 220 clears site -1, as in the station theorem.
    Optionally overwrite sites >= -1 after 11 further ticks on a true hit.
    """
    if end < 0 or (defect is not None and defect < 0):
        raise ValueError("negative duration or defect index")
    left, right = min(at-121, -1)-end, max(at, -1)+end
    mask = (1 << (right-left+1))-1
    x = _seed(left, right) & mask
    if defect is not None and left <= 120*defect-1 <= right:
        x &= ~(1 << (120*defect-1-left))
    pin = 1 << (-1-left)
    events = set(requests)
    marks, gaps, beats, cleared, pairs = [], [], [], [], []
    for t in range(end+1):
        if t % 220 == 0 and t in events:
            if x & pin:
                cleared.append(t)
            x &= ~pin
        if interfere and cleared and t > cleared[0]+11:
            x = (x & (pin-1)) | ((mask ^ (pin-1)) if t % 3 else 0)
        if (x >> (at-11-left)) & 2047 == MARK:
            marks.append(t)
        pair = (x >> (at-1-left)) & 3
        pairs.append(pair)
        if pair != (x >> (at-121-left)) & 3:
            gaps.append(t)
        if t >= 440 and pairs[t-440] != pair:
            beats.append(t-440)
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    return Trace(tuple(marks), tuple(gaps), tuple(beats), tuple(cleared))


if __name__ == "__main__":
    for e in ((), (220, 660), (220, 660, 880), (220, 660, 880, 1100, 1320)):
        z = replay(3000, requests=e)
        print(e, "marks", z.marks[:4], "gap count", len(z.gaps))
