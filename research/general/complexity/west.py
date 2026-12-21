"""Recover every four-input truth table from one westbound clock.

A column j at time t is physical site j-t. Inputs are copied only at
time zero. The requested function changes just the two read coordinates.
"""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

PATTERN = (
    "110A1AA0B1ABAC01CBAACB00000B00D0CC1BBCC0100B0BBAACB0D0ADAADB"
    "0CB001BDB10BDCBC0D10BDB10A00CCCCABD1C00ADDCAD0A1CBC0AC01BB1"
)
TAPS = (3, 8, 29, 400)
COLUMNS = 34861
ENTRY = 512
READY = ENTRY + 16 * (COLUMNS - 1 - TAPS[-1])


def board(k):
    """A,B,C,D are the bits of k in order of increasing significance."""
    if not 0 <= k < 16:
        raise ValueError("four input bits required")
    return Row(PATTERN.translate(str.maketrans("ABCD", f"{k:04b}"[::-1])))


def prefix(k):
    """The first 401 columns never depend on a site further east."""
    state = int(board(k).data[::-1], 2)
    mask = (1 << (TAPS[-1]+1)) - 1
    words = []
    for t in range(ENTRY+17):
        if t >= ENTRY:
            words.append(state)
        state = ((state << 2) ^ ((state << 1) | state)) & mask
    if words[-1] != words[0]:
        raise AssertionError("missing return")
    return tuple(words[:-1])


@cache
def phases():
    """Find the phase offset of every input relative to input zero."""
    words = prefix(0)
    keys = [sum((w >> j & 1) << b for b, j in enumerate(TAPS)) for w in words]
    offsets = tuple(keys.index(k) for k in range(16))
    for k, d in enumerate(offsets):
        if words[d:]+words[:d] != prefix(k):
            raise AssertionError("input does not select a phase")
    return offsets


def following(a, b):
    """Reconstruct one more temporal word. A high in b resets its successor."""
    if not b:
        raise ValueError("no synchronizing pulse")
    start = (b & -b).bit_length()-1
    q = word = 0
    for t in range(start, start+16):
        r = t % 16
        q = (a >> r & 1) ^ ((b >> r & 1) | q)
        word |= q << ((r+1) % 16)
    return word


@cache
def columns():
    """Generate the certificate from the literal input, without reading Lean."""
    words = prefix(0)
    lanes = [sum((x >> j & 1) << r for r, x in enumerate(words))
             for j in range(TAPS[-1]+1)]
    while len(lanes) < COLUMNS:
        lanes.append(following(*lanes[-2:]))
    return tuple(lanes)


def archive():
    """Produce the exact balanced expression in ComplexityWestArchive.lean."""
    digits = b"".join(x.to_bytes(2, "little") for x in columns())[::-1].hex().lstrip("0")
    leaves = [digits[::-1][i:i+1024][::-1] for i in range(0, len(digits), 1024)]

    def compact(parts):
        if len(parts) == 1:
            return "0x"+parts[0]
        k = len(parts)//2
        return f"({compact(parts[:k])} |||\n  ({compact(parts[k:])} <<< {4096*k}))"

    return compact(leaves)


def decode(word):
    """Convert phase order to ordinary binary input order."""
    return sum((word >> d & 1) << k for k, d in enumerate(phases()))


@cache
def locations():
    """One pair (column, extra ticks) per truth table, least column first."""
    seen = {}
    for i, word in enumerate(columns()):
        for d in range(16):
            seen.setdefault(word, (i, d))
            word = (word >> 1) | ((word & 1) << 15)
    return {decode(w): place for w, place in seen.items()}


def read(table, lap=0):
    """Return ordinary (tick, site) for a 16-bit truth table and repeat number."""
    if not 0 <= table < 65536 or lap < 0:
        raise ValueError("expected a 16-bit table and nonnegative repeat number")
    i, d = locations()[table]
    tick = READY + d + 16*lap
    return tick, i-tick


def replay(full=False, backend="auto"):
    """Check all assignments and 16 ticks on the actual two-sided light cone."""
    if full and (backend == "python" or not EXE.is_file()):
        raise ValueError("build orbit_fast before running the full replay")
    tick, width = (READY, COLUMNS) if full else (ENTRY, TAPS[-1]+1)
    expected = ["".join(str(x >> d & 1) for x in columns()[:width]) for d in range(16)]
    windows = [(t, -t, width) for t in range(tick, tick+16)]
    for k, shift in enumerate(phases()):
        engine, actual = sample(board(k), windows, backend=backend)
        if actual != expected[shift:]+expected[:shift]:
            raise AssertionError(f"unexpected history on input {k}")
    return engine


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=lambda t: int(t, 0), default=0x6996,
                     help="bit k is the desired output on input k (default parity)")
    cli.add_argument("--full", action="store_true", help="check all 34,861 columns")
    cli.add_argument("--archive", action="store_true", help="print the Lean numeral only")
    args = cli.parse_args()
    if args.archive:
        print(archive())
        return
    print(f"{len(locations())} tables on {len(PATTERN)} sites, phases {phases()}")
    t, site = read(args.table)
    print(f"table {args.table:#06x}, tick {t}, site {site}, column {t+site}")
    print(replay(args.full), "all 16 assignments at", READY if args.full else ENTRY)


if __name__ == "__main__":
    main()
