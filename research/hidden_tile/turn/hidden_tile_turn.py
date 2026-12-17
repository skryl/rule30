"""Read a single cell into a regenerating unary gate with a fixed Rule 30 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.buffer.hidden_tile_buffer import DRIVE, IDLE, MARKER, _inverse, _stripe
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

COMMANDS = {"0": (0, 0), "1": (0, 1), "I": (1, 0), "N": (1, 1)}
BASE = 0x1762334F58AA28A140BC43B5171C848B2D0
KEEP = 0x18000000000000000000000000000000000
FLIP = 0x356E000000000000000000000000000000
PIN = 0x3999B9983398D8CC396C333336366598DB0
TONE = "".join(str((PIN >> (2 * i)) & 3) for i in range(69)) + IDLE[:9]


def packet(command):
    k, f = COMMANDS[command]
    return f"{BASE ^ k * KEEP ^ f * FLIP:0137b}"[::-1]


def _under(data, n):
    for start in (68, 51, 34, 17, 0):
        part = TONE[start:min(start + 17, n)]
        data = _inverse(data, len(part), part.ljust(17, "0"))
    return data


@lru_cache(maxsize=3)
def _terminal(count):
    n = 86 * count + 80
    target = _stripe(-198, -194) + MARKER[:-1]
    tape = _inverse(target, 1, "00") + "001"
    cold = (WORDS[0] * (3 * n + 1))[-(78 * n + 1):]
    terminal = _inverse(tape, 68 * n + 10, DRIVE) + cold
    return _under(terminal, 69) + packet("I")


def initial_site(count):
    return 859 + 919 * count


def install(commands, initial):
    if not isinstance(commands, str) or set(commands) - set(COMMANDS):
        raise ValueError("expected 0, 1, I, N")
    if initial not in (0, 1):
        raise ValueError("expected an initial bit")
    count = len(commands)
    data = _terminal(count)
    for command in reversed(commands):
        data = _under(data, 78) + packet(command)
    if len(data) + 1 != 23138 + 24623 * count:
        raise AssertionError("wrong length")
    return Row(data + str(int(initial)), initial_site(count) - len(data), "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    states: str
    read: int
    reports: tuple[int, ...]
    intervention: tuple[int, int] | None
    changed: tuple[int, ...] | None


def replay(commands, initial, *, toggle=None, extra=18, backend="auto"):
    row = install(commands, initial)
    count = len(commands)
    if toggle is not None and (not isinstance(toggle, int) or not 0 <= toggle <= count):
        raise ValueError("choose an input, intermediate or final state")
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected a nonnegative number of extra ticks")
    j = initial_site(count)
    read = 5520 + 5926 * count
    windows = [(t, -194, len(MARKER)) for t in range(read + extra + 1)]
    probes = []
    b = int(initial)
    states = str(b)
    for i, c in enumerate(commands + "I"):
        k, f = COMMANDS[c]
        probes.append((78 * i, j - 59 * i - 137, packet(c) + str(b)))
        b = (b & k) ^ f
        probes.append((78 * i + 69, j - 59 * i - 63, str(b)))
        if i < count:
            states += str(b)
    for t, pos, data in reversed(probes):
        windows.insert(t, (t, pos, len(data)))
    name, values = sample(row, windows, backend)
    for t, pos, data in probes:
        if values.pop(t) != data:
            raise AssertionError(("incorrect packet or live state", t, pos))
    reports = tuple(t for t, word in enumerate(values) if word == MARKER)
    if reports != (read,) * b:
        raise AssertionError(("incorrect alarm", reports))
    changed = intervention = None
    if toggle is not None:
        intervention = (78 * toggle, j - 59 * toggle)
        probes = [(t, -194, len(MARKER)) for t in range(read + extra + 1)]
        _, values = sample(row, probes, backend, flip=intervention)
        changed = tuple(t for t, word in enumerate(values) if word == MARKER)
        sensitive = all(COMMANDS[c][0] for c in commands[toggle:])
        if changed != (read,) * (b ^ sensitive):
            raise AssertionError(("incorrect sensitivity", changed))
    return name, Result(states, read, reports, intervention, changed)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("commands")
    arg.add_argument("initial", type=int)
    arg.add_argument("--toggle", type=int)
    arg.add_argument("--backend", default="auto")
    args = arg.parse_args()
    print(*replay(args.commands, args.initial, toggle=args.toggle, backend=args.backend))
