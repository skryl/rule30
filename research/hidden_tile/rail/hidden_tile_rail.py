"""A compact moving memory in Rule 30 with an optional command sequence."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.buffer.hidden_tile_buffer import COMMANDS, IDLE, LINE, PATCH, _inverse
from research.hidden_tile.loop.hidden_tile_loop import _cross
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BASE = 0xA0A9CA53F4


def direct(bit):
    """One independent bit at physical site 11 in a 40-cell seed."""
    if bit not in (0, 1):
        raise ValueError("expected one input bit")
    return Row(f"{BASE | (bit << 11):040b}"[::-1], 0, WORDS[0][::-1], "0")


def _padded(commands):
    if not isinstance(commands, str) or set(commands) - set(COMMANDS):
        raise ValueError("expected commands from K, P, G, X")
    return commands + "P" * (16 - len(commands) % 17)


@lru_cache(maxsize=3)
def _load(padded):
    d = 48 + 830 * len(padded)
    if d % 17:
        raise AssertionError("period out of phase")
    repeats = 6 * (d // 17) + 1
    data = WORDS[0] * repeats
    for c in reversed(padded):
        a, reset = COMMANDS[c]
        data = _inverse(_cross(data, reset), 782, IDLE)[3 * 782:] + LINE[a]
    data = _cross(data, 0)
    start = -d - 26 * repeats
    if start + len(data) != 141 * len(padded) + 17:
        raise AssertionError("wrong program length")
    return data, start


def install(commands, initial):
    """Load the program independently of its one physical carry-in cell."""
    if initial not in (0, 1):
        raise ValueError("expected an initial bit")
    data, start = _load(_padded(commands))
    source = BASE ^ (0 if initial else 32)
    return Row(data + f"{source:040b}"[::-1], start, WORDS[0][::-1], "0")


@dataclass(frozen=True)
class Result:
    first: tuple[int, int]
    reads: str
    intervention: tuple[int, int] | None
    changed: str | None


def replay(bit, count, commands=None, *, write=None, clear=None, backend="auto"):
    """Sample a single ordinary orbit and an optional one-site diagnostic."""
    if not isinstance(count, int) or count <= 0:
        raise ValueError("expected a positive sample count")
    if write is not None and (not isinstance(write, int) or not 0 <= write < count):
        raise ValueError("expected a sample index")
    if commands is None:
        row = direct(bit)
        padded = ""
        tick, site = 0, 11
    else:
        row = install(commands, bit)
        padded = _padded(commands)
        tick, site = 48 + 830 * len(padded) + 68, 1
    if clear is not None and (write is not None or commands is None or
                              not isinstance(clear, int) or not 0 <= clear < len(commands) or
                              commands[clear] not in "PG"):
        raise ValueError("choose one P or G command for a separate candidate test")
    probes = []
    for i in range(len(padded)):
        t, x = 48 + 830 * i, 141 * (len(padded) - i)
        probes.extend([(t, x - 906, 906), (t + 782, x - 189, 65),
                       (t + 782, x - 119, 1), (t + 830, x - 136, 1)])
    probes.extend((tick + 68 * i, site - 10 * i, 1) for i in range(count))
    name, values = sample(row, probes, backend)
    b = int(bit)
    for i, c in enumerate(padded):
        a, reset = COMMANDS[c]
        packet, patch, candidate, out = values[4 * i:4 * i + 4]
        if (packet, patch, int(candidate)) != (LINE[a], PATCH[reset], b | a):
            raise AssertionError(("command mismatch", i))
        b = 0 if reset else b | a
        if int(out) != b:
            raise AssertionError(("carry mismatch", i))
    reads = "".join(values[-count:])
    expected = b if commands is None else 1 - b
    if reads != str(expected) * count:
        raise AssertionError("memory mismatch")
    flip = changed = None
    if write is not None:
        if expected == 0:
            flip = probes[write - count][:2]
            changed = "".join(sample(row, probes[-count:], backend, flip=flip)[1])
            if changed != "0" * (write + 1) + "1" * (count - write - 1):
                raise AssertionError("write did not persist")
        else:
            changed = reads
    if clear is not None:
        changed = reads
        if values[4 * clear + 2] == "1":
            flip = probes[4 * clear + 2][:2]
            changed = "".join(sample(row, probes[-count:], backend, flip=flip)[1])
        if (changed != reads) != (flip is not None and set(commands[clear + 1:]) <= {"P"}):
            raise AssertionError("wrong sensitivity to the candidate")
        if changed != reads and (reads != "0" * count or changed != "1" * count):
            raise AssertionError("candidate failed to persist")
    return name, Result((tick, site), reads, flip, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("--commands")
    parser.add_argument("--write", type=int)
    parser.add_argument("--clear", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.bit, args.count, args.commands, write=args.write,
                  clear=args.clear, backend=args.backend))
