"""Compile a finite prefix of commands in a fixed Rule 30 background."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import chain, cycle

from research.general.watched.watched import tick, number


def _period():
    # Time traces at sites 0 and 1, low bit first. Solve leftward.
    a, b = 958, 640
    for _ in range(155):
        yield a & 1
        rotate = (a >> 1) | ((a & 1) << 9)
        a, b = rotate ^ (a | b), a
    assert (a, b) == (958, 640)


# In outward order, starting at site zero.
WALL = bytes(_period())
STABLE = frozenset((
    164, 420, 676, 1188, 1700, 2212, 2724, 3236, 3748, 4260, 4516,
    4772, 5284, 5796, 6052, 6308, 6564, 6820, 7332, 7844, 8100,
))
GATES = (
    0x1, 0x6569, 0x67D39, 0x214A2, 0x2D19, 0x1C09, 0x7539, 0x25DF0,
    0x420D, 0x46E59, 0x9ED, 0xE2C09, 0x673F0, 0x677F6, 0x64EF, 0x52,
)


COUNTS = (5, 11, 37, 55, 21, 25, 43, 31, 27, 75, 39, 19, 15, 83, 23, 13)


def select(op, a, b):
    """Only the pass count depends on the operation."""
    if not 0 <= op < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a four-bit opcode and two one-bit inputs")
    return hold(COUNTS[op]), 0x220AB6 | (a << 13) | (b << 52)


def gate(op, a, b):
    if not 0 <= op < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a four-bit opcode and two one-bit inputs")
    return GATES[op] | (a << 15) | (b << 16)


def hold(count, terminal=()):
    if count < 0:
        raise ValueError("negative pass count")
    return (3,) * count + tuple(terminal)


def program(count, aligned=True):
    """End the four-tick loop and branch on the fresh bit at site 2."""
    extra = (-4 * count) % 10 if aligned else 0
    return hold(count, (0, 54 + extra, 3))


def plan(commands):
    bits = bytearray()
    for n in commands:
        if n < 0:
            raise ValueError("negative command")
        bits.append(0)
        bits.extend(b"\1" * n)
    if len(bits) % 2:
        raise ValueError("the command prefix must have even total length")
    return bytes(bits)


def _repeat(size):
    return (WALL * ((size + 154) // 155))[:size]


def _shove(row, c):
    high = bytearray(len(row))
    a, b = c, 0
    for j, x in enumerate(row):
        high[j] = a
        a, b = x ^ (a | b), a
    return high


@lru_cache(maxsize=64)
def _left(bits):
    # Every two backward ticks need only 31 more free cells.
    # This depends solely on the commands, never on the suffix.
    row = b""
    for j in range(len(bits), 0, -2):
        row += WALL[:31]
        row = _shove(_shove(row, bits[j - 1]), bits[j - 2])
    return bytes(row)


def patch(commands):
    """Return positions 0, -1, ..., -width+1 in that order."""
    return _left(plan(commands))


def cone(commands, word, ticks):
    """Run the full physical cone. The control never touches a later row."""
    if ticks < 0 or word < 0:
        raise ValueError("negative argument")
    left = patch(commands)
    size = ticks + 1
    left = left[:size] + _repeat(max(0, size - len(left)))
    row = int(left.translate(bytes.maketrans(b"\0\1", b"01")), 2)
    row |= word << (ticks + 2)
    for _ in range(ticks + 1):
        yield row >> ticks  # low bits are sites 0, 1, ...
        row = (row << 1) ^ (row | (row >> 1))


@dataclass(frozen=True)
class Replay:
    first: int | None
    stable: int | None

    @property
    def status(self):
        if self.first is not None:
            return f"first 01 at tick {self.first}"
        if self.stable is not None:
            return f"permanently silent, safe prefix at tick {self.stable}"
        return "no report yet, later behavior unknown"


def replay(commands, word, ticks=512):
    """Check every simulated comparison against an independent command run."""
    commands = tuple(commands)
    physical = iter(cone(commands, word, ticks))
    x = word << 1
    t = 0
    stable = None
    for j, p in enumerate(chain(commands, cycle((5, 3)))):
        if j >= len(commands) and (j - len(commands)) % 2 == 0:
            if x % 8192 in STABLE:
                if stable is None:
                    stable = t
            else:
                assert stable is None
        for k in range(p + 1):
            c = int(k > 0)
            actual = next(physical)
            assert actual == ((x << 1) | c)
            if actual & 3 == 2:
                assert stable is None
                return Replay(t, None)
            if t == ticks:
                return Replay(None, stable)
            x = tick(c, x)
            t += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", type=number, default=0x52)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--select", type=number, nargs=3, metavar=("OP", "A", "B"))
    group.add_argument("--gate", type=number, nargs=3, metavar=("OP", "A", "B"))
    parser.add_argument("--passes", type=int, default=13)
    parser.add_argument("--continue-loop", action="store_true",
                        help="go straight to the six/four-tick loop")
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    if args.select:
        commands, word = select(*args.select)
    else:
        word = gate(*args.gate) if args.gate else args.word
        commands = hold(args.passes) if args.continue_loop else program(args.passes)
    ticks = args.ticks if args.ticks is not None else len(plan(commands)) + 640
    result = replay(commands, word, ticks)
    print(f"Input {word:#x} with {len(patch(commands))} control cells")
    print(result.status)


if __name__ == "__main__":
    main()
