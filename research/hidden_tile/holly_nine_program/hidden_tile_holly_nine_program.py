"""Compile a nine-state table to a probe and 99 quiet Rule 30 visits."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import findall

from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, OPS, PERIOD, advance,
                                            expand, replay)

TICKS = 100*PERIOD
INVERSE = (6, 1, 5, 0, 3, 2, 4, 8, 7)


@lru_cache(maxsize=1)
def keys():
    source = (REPO_ROOT/"Rule30"/"HiddenTileHollyNineKey.lean").read_text()
    table = source.split("def table : List Nat := [", 1)[1].split("]", 1)[0]
    entries = tuple(int(s, 16) for s in findall(r"0x[0-9a-f]+", table))
    if len(entries) != 162:
        raise ValueError("expected 162 swap and merge words")
    return tuple(tuple(int(s) for s in f"{n:011d}"[::-1]) for n in entries)


def action(program, i):
    for op in program:
        pre, post = OPS[op]
        i = advance(post, (ALTERNATE if op == 8 else ARRIVE)[advance(pre, i)])
    return i


def compile_table(table):
    table = tuple(table)
    if len(table) != 9 or any(b not in range(9) for b in table):
        raise ValueError("expected nine digits from 0 to 8")
    out = [5]
    image = list(range(9))
    for i, j in enumerate(INVERSE):
        a, b = image[i], table[j]
        merge = b in image[:i]
        out.extend(keys()[81*merge+9*a+b])
        image = [b if v == a else a if v == b and not merge else v for v in image]
    if len(out) != 100 or any(len(expand(OPS[k][0])) >= 5 for k in out[1:]):
        raise AssertionError("incorrect alarm schedule")
    if tuple(action(out, i) for i in range(9)) != table:
        raise AssertionError("incorrect compiled table")
    return tuple(out)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", help="nine output digits, one per input")
    parser.add_argument("--replay", type=int, metavar="PHASE",
                        help="run the full 1,228,700-tick Rule 30 cone for PHASE")
    args = parser.parse_args()
    try:
        table = tuple(map(int, args.table))
        program = compile_table(table)
        print("".join(map(str, program)), flush=True)
        if args.replay is not None:
            actual, seq = replay(program, args.replay)
            assert seq[-1] == table[args.replay]
            print(actual, args.replay, "->", seq[-1], "in", TICKS, "ticks")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
