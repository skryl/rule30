"""A running register steers the selected column after a separate query selects its row."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import binary
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge import install as converter
from research.hidden_tile.follow.hidden_tile_follow_path import WORDS, plate
from research.hidden_tile.follow.hidden_tile_follow_unary import fields


SITE = -1913


@dataclass(frozen=True)
class Record:
    bits: str
    payload: str

    def __post_init__(self):
        if len(binary(self.payload)) != len(binary(self.bits))+1:
            raise ValueError("m toggle bits need m+1 payload bits")

    def program(self):
        return "".join(("N" if b == "1" else "H")+"SN"*73+"H"*7 for b in self.bits)

    def code(self):
        literals = "".join(d+"H" for d in self.payload)
        return self.program()+"1"+literals+"0"+self.program()+"1"*16


@cache
def piece(op, p):
    read = plate(1, p)
    if op == "S":
        return read
    return f"{fields(op)[(p+13)%34]:03789b}"[::-1]+read


def expand(f, m):
    if not binary(f):
        return ""
    return "0"*(365*m)+("0"*(730*m+72)).join(f)


def install(f, g, records):
    n = len(binary(f))
    if len(binary(g)) != n or len(records) != n:
        raise ValueError("one record for each input position")
    m = len(records[0].bits) if n else 0
    if any(len(r.bits) != m for r in records):
        raise ValueError("all records must have the same width")
    ops = "".join(r.code() for r in records)+"H"*((-n*(164*m+20)) % 796)+"S"
    p, chunks = 22, []
    for op in ops:
        chunks.append(piece(op, p))
        p = (p+(13 if op == "S" else 32)) % 34
    west = "".join(reversed(chunks))
    left = "".join(plate(1, (p+13*k) % 34)[::-1] for k in range(34))
    return converter(expand(f, m), expand(g, m), western=west, left=left)


@dataclass(frozen=True)
class Reply:
    backend: str
    time: int | None
    bit: int | None
    later: int | None
    row: int | None
    column: int | None


def replay(f, g, records, *, flip=None, backend="auto"):
    """Watch the 17-bit detector, then use its date to identify the selected row and column.

    A diagnostic flip takes a row index and changes its entrance register. This
    index is supplied by the caller. A regular replay makes no interventions.
    """
    x = install(f, g, records)
    n = len(records)
    m = len(records[0].bits) if n else 0
    width = 991536*m+99660
    base = 8728+490785*m
    end = base+width*max(n-1, 0)+9966*m
    if backend == "auto" and not EXE.is_file() and end > 20000:
        raise RuntimeError("build orbit_fast to run a large table")
    if flip is not None and not 0 <= flip < n:
        raise ValueError("the diagnostic requires a row in the table")
    change = None if flip is None else (1244+124100*m+flip*width, 569+124100*m)
    hits = []
    for d, word in enumerate(WORDS):
        engine, t = first(x, word, end, backend, site=SITE, flip=change)
        if t is not None:
            hits.append((t, d))
            end = t
    if not hits:
        return Reply(engine, None, None, None, None, None)
    t, d = min(hits)
    row, offset = divmod(t-base, width)
    col, rem = divmod(offset, 9966)
    if rem or row < 0 or row >= n or col > m:
        raise AssertionError("report outside the table")
    _, (later,) = sample(x, [(t+3742, -3154, 1)], engine, flip=change)
    return Reply(engine, t, d, int(later), row, col)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f")
    parser.add_argument("g")
    parser.add_argument("records", nargs="+", help="toggle string,payload string")
    parser.add_argument("--flip", type=int, help="diagnostic row whose entrance to flip")
    args = parser.parse_args()
    records = [Record(*s.split(",")) for s in args.records]
    print(replay(args.f, args.g, records, flip=args.flip))
