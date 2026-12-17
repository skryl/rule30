"""One stationary Rule 30 pulse for an expanding two-counter instruction."""
from argparse import ArgumentParser
from functools import cache

from research.general.return_loops.reflect_loop import Compiler, packed, temporal_columns, ticks

SCALE = 6 * 177 * 179
MARKER = 0x19dcd3f74254b9b1caceae2a5af4a1ecc2e9a3cd8e56756a3a9
PATTERN = int(f"{MARKER:0201b}"[::-1], 2) | (1 << 201)
MASK = (1 << 202) - 1
GATES = {"H": ("hold", 0), "F": ("1", 0), "S": ("0", 0)}
PERIOD = {"double": "S", "even": "F", "triple": "SFS"}


def duet(holds):
    if holds < 1:
        raise ValueError("the first marker requires a following hold")
    return "F" + "H" * holds + "F" * 179


def program(kind, n):
    """Truncate a periodic command strip. No predicted exit or remainder."""
    if n <= 0:
        raise ValueError("positive magnitude required")
    if kind == "halt":
        return duet(1)
    period = PERIOD[kind]
    short = 4 if kind == "triple" else 3
    length = short * 179 * n - 1
    head = (period * (length // len(period) + 1))[:length]
    return head + "F" + duet(177 * ((6-short) * n - 1))


def duration(commands):
    """Include both shutdown commands."""
    return 358 + sum(ticks(GATES[c]) for c in commands)


def western(commands, width):
    """Site zero is the top bit. The following 13 data bits start at bit width."""
    compiler = Compiler(width)
    first, period = temporal_columns()
    tail = packed((first + period * (1 + compiler.width // 816))[:compiler.width])
    code = compiler.program([GATES[c] for c in commands], tail)
    return int(format(code, f"0{compiler.width}b")[-width:][::-1], 2)


def raw(commands, extra=34):
    """One unmodified light cone over the program, shutdown and extra ticks."""
    if extra < 0:
        raise ValueError("negative observation time")
    stop = duration(commands) + extra
    width = stop + 201
    x = western(commands + "HH", width) | (87 << width)
    hits = []
    for t in range(stop + 1):
        if (x >> (width-201)) & MASK == PATTERN:
            hits.append(t)
        x = (x << 1) ^ (x | (x >> 1))
    return hits


@cache
def window(commands):
    """At most three commands suffice to supply the next 384 western bits."""
    return western(commands, 384)


def segmented(commands, edit=None):
    """Use fresh western prefixes and carry the actual returned 13-bit word.

    During each command the 202-site match is checked on every tick.
    Eastern sites beyond the returned word are free at each handoff.
    An optional command index toggles site −3 of a physical flip gate.
    """
    if edit is not None and (not 0 <= edit < len(commands) or commands[edit] != "F"):
        raise ValueError("the selected command must be a flip")
    commands += "HH"
    port = 87
    hits = []
    t = 0
    for i, c in enumerate(commands):
        x = window(commands[i:i+3]) | (port << 384)
        if edit == i:
            x ^= 1 << 380
        for _ in range(ticks(GATES[c])):
            if (x >> 183) & MASK == PATTERN:
                hits.append(t)
            x = (x << 1) ^ (x | (x >> 1))
            t += 1
        port = (x >> 384) & 8191
    return hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=(*PERIOD, "halt"))
    parser.add_argument("magnitude", type=int)
    args = parser.parse_args()
    code = program(args.kind, args.magnitude)
    hits = segmented(code)
    print(f"{len(code)+2} commands, {duration(code)} ticks, hits {hits}")
    if len(hits) == 1:
        print(f"new magnitude {args.magnitude + hits[0] // SCALE}")
