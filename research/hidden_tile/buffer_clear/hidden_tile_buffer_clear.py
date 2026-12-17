"""Causal test of one generated candidate cell in the ripple carry."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.buffer.hidden_tile_buffer import COMMANDS, MARKER, _timing, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def raw(bits):
    """Each pair is a separate data bit followed by an enable bit."""
    if len(binary(bits)) % 2:
        raise ValueError("expected an even number of bits")
    return "".join("KPXG"[int(bits[i:i + 2], 2)] for i in range(0, len(bits), 2))


@dataclass(frozen=True)
class Test:
    tick: int
    site: int
    candidates: tuple[int, ...]
    carries: tuple[int, ...]
    reports: tuple[int, ...]
    altered: tuple[int, ...]
    altered_reports: tuple[int, ...]


def check(commands, index, *, extra=18, backend="auto"):
    if not isinstance(index, int) or not 0 <= index < len(commands):
        raise ValueError("expected a valid command index")
    if commands[index] not in ("G", "P"):
        raise ValueError("the chosen command must be Generate or Propagate")
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row = install(commands)
    count = len(commands)
    _, j, end = _timing(count)
    read = 830 * count + end + 1
    cells = tuple((830 * i + 782, j + 141 * (count - i) - 119) for i in range(count))
    probes = sorted((t + dt, site + dx, 1) for t, site in cells
                    for dt, dx in ((0, 0), (48, -17)))
    windows = [(q, -194, 193) for q in range(read + extra + 1)]
    for t, site, width in reversed(probes):
        windows.insert(t, (t, site, width))

    def trace(flip):
        name, samples = sample(row, windows, backend, flip=flip)
        values = tuple(int(samples.pop(t)) for t, _, _ in probes)
        hits = tuple(t for t, data in enumerate(samples) if data == MARKER)
        expected = []
        carry = 0
        for i, command in enumerate(commands):
            bit, clear = COMMANDS[command]
            candidate = bit | carry
            carry = 0 if clear or cells[i] == flip else candidate
            expected += [candidate, carry]
        if values != tuple(expected) or hits != (read,) * carry:
            raise AssertionError(("carry diagnostic", flip, values, expected, hits))
        return name, values, hits

    name, ordinary, hits = trace(None)
    tick, site = cells[index]
    # The sampled candidate is the value immediately before the diagnostic.
    if ordinary[2 * index]:
        _, altered, result = trace((tick, site))
    else:
        altered, result = ordinary, hits
    pivotal = ordinary[2 * index] and all(c == "P" for c in commands[index + 1:])
    if bool(hits and not result) != bool(pivotal):
        raise AssertionError("incorrect sensitivity")
    return name, Test(tick, site, ordinary[::2], ordinary[1::2], hits, altered[1::2], result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands")
    parser.add_argument("index", type=int)
    parser.add_argument("--raw", action="store_true", help="alternating data and enable bits")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*check(raw(args.commands) if args.raw else args.commands, args.index, backend=args.backend))
