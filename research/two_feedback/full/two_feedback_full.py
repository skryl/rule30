"""Compile and replay the stationary two-counter feedback simulation."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import CODE, CLOCK, _ground
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback import PACKETS, MASK
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.parity.two_feedback_parity import DETECTOR


def letters(x, h):
    """The zipped unary tracks. A final inverter preserves the live bit."""
    if min(x, h) < 0:
        raise ValueError("negative counter")
    return ("01",)*min(x, h) + ("10",)*max(x-h, 0) + ("00",)*max(h-x, 0) + ("10",)


def _prepend(q, tail, clocks, ground, stripe, k):
    """Invert the 13-tick, 19-cell command, extending to the fixed stripe."""
    clocks = clocks+1 if q == CLOCK else 0
    prefix = ground[:19*clocks] if clocks else f"{q:019b}"
    state = int(prefix[-26:], 2)
    out = list(prefix)
    last = len(prefix)
    for i in range(len(prefix), 72*k):
        target = tail[i-19] if i-19 < len(tail) else stripe[i-19]
        bit = (ord(target) ^ _evolve(state << 1, 13)) & 1
        state = ((state << 1) | bit) & ((1 << 26)-1)
        out.append(str(bit))
        if out[-1] != stripe[i]:
            last = i+1
        if i-19 >= len(tail) and i+1 >= last+26:
            break
    return "".join(out[:last]), clocks


def _clear(tape, n, d):
    """Check only the detector's negative 64 sites, for every right input."""
    t = 520*n
    offset = 6*(40*n+d)
    if offset < t:
        return False
    z = int(tape[offset-t:offset+64+t], 2)
    for j in range(t, -1, -1):
        if (z >> j) & ((1 << 64)-1) == 0xaaaaaaaaaaaaaaaa:
            return False
        z ^= (z >> 1) | (z >> 2)
    return True


def _build(qs, d, check):
    """Independent scalar inverse retained as a compiler test oracle."""
    total = d+40*len(qs)
    stripe = "10"*(36*total)
    ground = _ground(19*total)
    tail, clocks = "", 0
    cmds = [CLOCK]*d
    for q in reversed(qs):
        cmds.extend([CLOCK]*39 + [CODE[q]])
    for k, q in enumerate(cmds, 1):
        tail, clocks = _prepend(q, tail, clocks, ground, stripe, k)
        if check and k > d and (k-d) % 40 == 0:
            if not _clear(tail + stripe[len(tail):], (k-d)//40, d):
                return None
    return (tail + stripe[len(tail):])[::-1]


@lru_cache(maxsize=32)
def _tape(qs):
    n = len(qs)
    tape = compact(qs, 12+48*n)
    if tape is None:
        # Unconditional bound from Pad.wide. This branch can be expensive.
        tape = fast(qs, 12+81640*n)
    return tape


def seed(x, h, b=0):
    """Physical X=x, Y=h+b. The entire left part is independent of b."""
    if b not in (0, 1):
        raise ValueError("b must be a bit")
    tape = _tape(letters(x, h))
    return Row(tape + f"{PACKETS[b]:0102b}"[::-1], -66*(len(tape)//72), "10")


class Trace(NamedTuple):
    x_zero: tuple[int, ...]
    high_zero: tuple[int, ...]
    register: tuple[int, ...]
    flags: tuple[int, ...]
    hits: tuple[int, ...]


def replay(row, edit=None):
    """Direct Rule 30 through the permanent pin, using only patch geometry.

    No source state is given. Edits complement the one active flag after
    measuring it. The hit test is a raw 137-bit equality at every tick.
    """
    total, rem = divmod(len(row.data)-102, 72)
    if rem or total < 40 or row.start != -66*total or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    horizon = 13*total+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    x_zero, high_zero, register, flags, hits = [], [], [], [], []
    for t in range(horizon+1):
        n, dt = divmod(t, 520)
        j = 6*total-240*n-lo-t
        if not x_zero or not x_zero[-1]:
            if dt == 0:
                register.append(PACKETS.index((z >> j) & MASK))
                high_zero.append((z >> (j-13)) & 1)
                empty = 1-((z >> (j-1)) & 1)
                marker = high_zero[-1] & (z >> (j-763))
                x_zero.append(empty | marker)
            if dt == 98:
                flags.append((z >> (j+25)) & 1)
                if n == edit:
                    z ^= 1 << (j+25)
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    if edit is not None and not 0 <= edit < len(flags):
        raise ValueError("edit must select an active pass")
    return Trace(tuple(x_zero), tuple(high_zero), tuple(register), tuple(flags), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    parser.add_argument("--low", type=int, choices=(0, 1), default=0)
    parser.add_argument("--edit", type=int, help="zero-based index of one active decision")
    args = parser.parse_args()
    print(replay(seed(args.x, args.h, args.low), args.edit))
