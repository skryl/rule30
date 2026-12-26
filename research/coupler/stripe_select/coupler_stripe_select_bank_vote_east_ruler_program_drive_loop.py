"""Reconstruct the four-order loop table and replay all physical instructions."""

from argparse import ArgumentParser
from collections import deque
from itertools import product
import re

from research import REPO_ROOT
from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row

MODULE = "CouplerStripeSelectBankVoteEastRulerProgramDrive"


def columns():
    """Extend a period-64 eastern pair one column to the west.

    The new column toggles by the OR of its two eastern neighbors.
    Its trace closes exactly when the mask has even weight. Both
    choices of initial bit are legal in that case.
    """
    mask = (1 << 64)-1
    work = deque([(mask, 0, 1)])
    seen = {(mask, 0)}
    while work:
        a, b, high = work.popleft()
        yield a, b, high
        delta = a | b
        if delta.bit_count() % 2:
            continue
        # Parallel prefix xor. Bit t+1 includes the mask at t.
        for i in range(6):
            delta = (delta ^ (delta << (1 << i))) & mask
        first = (delta << 1) & mask
        for west in (first, first ^ mask):
            if (west, a) in seen:
                continue
            seen.add((west, a))
            work.append((west, a, (high << 1) | (west & 1)))


def program(a, b):
    """Compose four groups of sixteen triangular permutations."""
    result = 0
    for k in range(4):
        v = w = z = 0
        for _ in range(16):
            z ^= a | v
            w ^= ~a
            v ^= a | b
            a >>= 1
            b >>= 1
        result |= ((v & 1) | ((w & 1) << 1) | ((z & 1) << 2)) << (3*k)
    return result


def search():
    table = {}
    for a, b, high in columns():
        table.setdefault(program(a, b), high)
        if len(table) == 4096:
            return [table[i] for i in range(4096)]
    raise AssertionError("missing orders")


def constants(module, name):
    path = REPO_ROOT / "Rule30" / (MODULE+module+".lean")
    body = path.read_text().split("def "+name+" : Nat → Nat\n", 1)[1].split("\n\n", 1)[0]
    return [int(x, 16) for x in re.findall(r"=> 0x([0-9a-f]+)", body)]


def loop_table():
    rows = constants("LoopCode", "table")
    return [(page >> (32*i+2)) & ((1 << 30)-1) for page in rows for i in range(256)]


def octet_table():
    rows = constants("OctetCode", "chart")
    return [(page >> (26*i)) & ((1 << 26)-1) for page in rows for i in range(16)]


def replay(table, period, count, backend):
    # Independent launch cones in one large physical row. No cone can
    # see a subsequent sample's seed during the measured interval.
    width = 32
    stride = width+2*period*count
    for start in range(0, len(table), 256):
        cases = [(start+j, u, f, g) for j, u in enumerate(table[start:start+256])
                 for f, g in product(range(2), repeat=2)]
        row = Row("".join(format((u << 2) | (f << 1) | g, f"0{stride}b")[::-1]
                          for _, u, f, g in cases))
        windows = [(t, j*stride+t, width)
                   for t in range(0, period*count+1, period) for j in range(len(cases))]
        engine, frames = suffix(row, windows, backend)
        for j, (p, u, f, g) in enumerate(cases):
            for m in range(count+1):
                value = int(frames[j+m*len(cases)][::-1], 2)
                if value & 3 != 2*f+g:
                    raise AssertionError((period, p, m, "data"))
                if period == 16:
                    if m % 4 == 0 and value >> 2 != u:
                        raise AssertionError((p, m, "controller"))
                    op = (p >> (3*(m % 4))) & 7
                    f, g = f ^ (op & 1), g ^ (f & (op >> 1)) ^ (op >> 2)
                else:
                    f ^= (p >> m) & 1
                    g ^= f
    return engine


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    table = loop_table()
    if len(table) != 4096 or max(table).bit_length() != 29:
        raise AssertionError("loop table")
    if args.search and table != search():
        raise AssertionError("regeneration")
    print(replay(table, 16, 8, args.backend), "4096 loops x 4 operands x 2 passes")
    octets = octet_table()
    if len(octets) != 256:
        raise AssertionError("octet table")
    print(replay(octets, 6, 8, args.backend), "256 octets x 4 operands")


if __name__ == "__main__":
    main()
