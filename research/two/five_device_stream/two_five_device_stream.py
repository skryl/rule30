"""Periodic dense device programs and direct finite prefixes of their orbits."""
from dataclasses import dataclass
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS


def _checked(commands):
    commands = tuple(commands)
    if any(not isinstance(q, int) or q not in range(1 << 19) for q in commands):
        raise ValueError("commands must be 19-bit words")
    return commands


def _packet(s):
    if s not in range(5):
        raise ValueError("expected a packet in 0 through 4")
    return f"{PACKETS[s]:08b}"[::-1]


@lru_cache(maxsize=12)
def _supply(commands, backend):
    # A temporary blank east supplies the 19k final high cells for inversion.
    if not commands:
        return ""
    state = 0
    for q in commands:
        state = _evolve((state << 19) | q, 13)
    target = f"{state:0{19*len(commands)}b}"[::-1]
    return inverse(13*len(commands), target, backend)


def prefix(commands, s=0, backend="auto"):
    """Install exactly the cells needed through the supplied 13-tick turns."""
    part = _supply(_checked(commands), backend)
    return Row(part+_packet(s), -len(part))


@dataclass(frozen=True)
class Exterior:
    patch: str
    period: str

    def row(self, s=0):
        return Row(self.patch+_packet(s), -len(self.patch), self.period)


def exterior(pre, cycle, *, limit=None, backend="auto"):
    """Compute the common exterior for a repeating stream of valid devices.

    The prefixes and cycle are flat lists of proved command words.
    The optional limit caps the number of spatial recurrence steps.
    A timeout gives no conclusion about the actual spatial period.
    """
    pre, cycle = _checked(pre), _checked(cycle)
    if not cycle:
        raise ValueError("the cycle must contain at least one command")
    start = _supply(pre+cycle, backend)
    width = 26*(len(pre)+len(cycle))
    mask = (1 << width)-1
    # As in the Lean search, use one calibration packet throughout.
    state = int((start+_packet(0))[::-1], 2) & mask
    seen, bits = {}, []
    while state not in seen:
        if limit is not None and len(bits) >= limit:
            raise TimeoutError(f"no repeated window in {limit} steps")
        seen[state] = len(bits)
        # The next bit is recovered by left permutivity. The return at
        # 13*M ticks equals that at 13*N shifted by 19*(M-N) sites.
        west = _evolve(state << 1, width//2)
        east = _evolve(state >> (19*len(cycle)-1), 13*len(pre))
        bit = (west ^ east) & 1
        bits.append(str(bit))
        state = ((state << 1) | bit) & mask
    split = seen[state]
    return Exterior("".join(reversed(bits[:split]))+start, "".join(bits[split:]))
