"""Read every byte boundary of the four-state Rule 30 transfer."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.quad.double_tape_quad import INITIAL, table, tape
from research.double_tape.quad_arithmetic.double_tape_quad_arithmetic import Byte, bank, observe
from research.double_tape.quad_report.double_tape_quad_report import QUAD, _extend
from research.double_tape.quad_watch.double_tape_quad_watch import IDENTITY, REVERSE
from research.double_tape.three_report.double_tape_three_report import WEST, cut
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

SKIP = (0, 2, 1, 3)
DELAY = 29970
SPAN = DELAY + 9170
WIDTH = 23312


def guard(target):
    """A disabled probe uses None. Every guard restores its input."""
    if target is not None and (type(target) is not int or target not in range(4)):
        raise ValueError("use a state 0 through 3 or None")
    shift = target or 0
    arm = REVERSE if target is None else IDENTITY
    enter = tuple(SKIP[(q - shift) % 4] for q in IDENTITY)
    leave = tuple((SKIP[arm[q]] + shift) % 4 for q in IDENTITY)
    return (enter, arm) + (SKIP,) * 6 + (leave,)


@lru_cache(maxsize=4)
def detector(backend="auto"):
    return tape([table(f) for f in guard(0)[1:-1]], backend) + "01"


@lru_cache(maxsize=4)
def _lower(program, probes, full, backend):
    ops = []
    for b, target in zip(program + (Byte("high", 0),), probes, strict=True):
        ops.extend(table(f) for f in guard(target))
        ops.append(b.loop())
    ops.extend(table(f) for f in guard(None))
    ops.append(QUAD.closing)
    inner = tape(ops, backend)
    return _extend(inner, INITIAL[0], backend) if full else inner


@dataclass(frozen=True)
class Installation:
    row: Row
    probes: tuple[int | None, ...]
    full: bool

    @property
    def erase(self):
        return SPAN * len(self.probes) + DELAY + 3330

    def hits(self, through=None, *, flip=None, backend="auto"):
        """Test all 23,312 bits every tick, including the row of an edit."""
        end = self.erase + 404 if self.full else -self.row.start - WIDTH
        if through is None:
            through = end
        _natural(through)
        if not self.full and through > end:
            raise ValueError("requested observation beyond the compact cone")
        if flip is not None:
            t, j = flip
            _natural(t)
            if t > through or not -WIDTH-through+t <= j < through-t:
                raise ValueError("edit outside the cone")
        x = packed(cone(self.row, -WIDTH-through, through))
        mask = (1 << WIDTH) - 1
        word = packed(detector(backend))
        found = []
        for t in range(through+1):
            if flip is not None and flip[0] == t:
                x ^= 1 << (flip[1] + WIDTH + through - t)
            if (x >> (through-t)) & mask == word:
                found.append(t)
            x ^= (x >> 1) | (x >> 2)
        return found


def job(x, y, *, size_x=None, size_y=None, state=3, probes=2, edit=None,
        full=True, backend="auto"):
    """Compile a row without its trace, then sample the two true byte banks.

    Supply a fixed target or one target per boundary, including before
    byte zero and after the last byte. None disables a probe.
    """
    if type(state) is not int or state not in range(4):
        raise ValueError("invalid station state")
    left = bank("initial", x, size_x)
    program = left + bank("relay", y, size_y)
    if isinstance(probes, int) or probes is None:
        probes = (probes,) * (len(program)+1)
    probes = tuple(probes)
    if len(probes) != len(program)+1:
        raise ValueError("expected a probe per boundary")
    if edit is not None and (x != 2 or state != 3 or edit[0] not in range(8*len(left))
                             or edit[1] not in (1, 2, 3)):
        raise ValueError("edit one of three X writes with X = 2 and entry state 3")
    lower = _lower(program, probes, full, backend)
    head = f"{INITIAL[state]:035b}"[::-1]
    row = Row(lower+head, -2-len(lower), WEST if full else "0", "0")
    part = Installation(row, probes, full)
    if row.start != (cut(part.erase) if full else -2-part.erase):
        raise AssertionError("misplaced guard")
    ticks = tuple(SPAN*i+DELAY for i in range(len(program)))
    return part, observe(row, program, ticks, len(left), state, edit, backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--size-x", type=int)
    parser.add_argument("--size-y", type=int)
    parser.add_argument("--target", type=int, choices=range(4), default=2)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("BIT", "WRITE"))
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    part, result = job(args.x, args.y, size_x=args.size_x, size_y=args.size_y,
                       probes=args.target, edit=args.edit, full=args.full)
    print("Station returns", [b.after for b in result.x + result.y])
    print("Edit", result.flip)
    print("Detector ticks", part.hits(flip=result.flip))
