"""Physical replay of the two self-timed gates and their diagnostic copies."""

from research import REPO_ROOT
import argparse
from pathlib import Path
import re
import subprocess

SOURCE = REPO_ROOT.joinpath("Rule30") / "QuickEchoData.lean"
ROWS = tuple(int(v, 16) for v in re.findall(r"=> 0x([a-f0-9]{100})", SOURCE.read_text()))
assert len(ROWS) == 32
TOKENS = {0x54 | (28 << 7): 0, 0x54 | (120 << 7): 1}
END = 437 + 24


def program(side, g, h):
    return ROWS[16*side+h] >> (25*g) & ((1 << 25)-1)


def word(side, g, h, a, b, suffix):
    p = program(side, g, h)
    assert p & (64 | 8192) == 0
    return p | (a << 6) | (b << 13) | (suffix << 445)


def left(j):
    return ((0x7D >> j) & 1) if j < 8 else int((j - 8) % 7 != 1)


def run(x, edit=None):
    """Evolve the whole detector cone one tick at a time."""
    origin = END + 7
    row = (x << (origin+1)) | sum(left(j) << (origin-j) for j in range(origin+1))
    windows, tags, active = [], [], set()
    for t in range(END+1):
        if edit and t == edit[0]:
            mask = 1 << (origin+2)
            row = (row | mask) if edit[1] else (row & ~mask)
        w = row >> (origin-6) & 32767
        windows.append(w)
        if w & 255 == 0x54:
            active.add(t)
        if w in TOKENS:
            tags.append((t, TOKENS[w]))
        row ^= (row >> 1) | (row >> 2)
        origin -= 1
    return windows, tags, active


def echo(windows, active, t, b):
    gap = 8 if b else 16
    assert windows[t+3] >> 8 & 1 == b
    assert windows[t+7] >> 7 & 3 == 3*b
    assert windows[t+gap] >> 9 & 3 == 3*b
    assert windows[t+gap+7] >> 7 & 3 == 3*(1-b)
    assert [d for d in range(1, 25) if t+d in active] == [gap, 24]


def replay(side, g, h, a, b, suffix=0, verbose=False):
    x = word(side, g, h, a, b, suffix)
    u, tags, active = run(x)
    t, result = tags[0]
    assert result == (g >> (a + 2*b) & 1)
    if verbose:
        print(f"program 0x{program(side, g, h):x}, first two tags {tags[:2]}")
        print(f"first latch at {t+3}, next NAND at {t+(8 if result else 16)}, rejoin at {t+24}")
        print(f"later tags through tick {END}", tags[2:])
    dates = []
    for value in (result, 1-result):
        if value == result:
            w, reports, frames = u, tags, active
        else:
            w, reports, frames = run(x, (t+3, value))
            assert w[:t+3] == u[:t+3] and w[t+3] ^ u[t+3] == 1 << 8
        assert reports[0] == (t, result)
        d, out = reports[1]
        assert t+8 <= d <= 437
        assert out == (h >> ((b if side else a) + 2*value) & 1)
        echo(w, frames, t, value)
        echo(w, frames, d, out)
        if verbose:
            print(f"latch {value}, second tag at {d} gives {out}")
        dates.append(d)
    return dates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--search", type=Path, help="path to compiled quick_echo_search")
    parser.add_argument("--run", nargs=5, type=int, metavar=("SIDE", "G", "H", "A", "B"))
    parser.add_argument("--suffix", type=lambda x: int(x, 0), default=0)
    args = parser.parse_args()
    if args.suffix < 0:
        parser.error("the suffix must be nonnegative")
    layouts = [(s, g, h) for s in range(2) for h in range(16) for g in range(16)]
    if args.search:
        found = subprocess.check_output([str(args.search.resolve())], text=True)
        assert list(map(int, found.split())) == [program(*p) for p in layouts]
        print("All 512 entries match the search.")
    if args.check:
        dates = [t for p in layouts for k in range(4)
                 for t in replay(*p, k & 1, k >> 1, args.suffix)]
        print(f"Checked {len(dates)} runs. Second tags range from tick {min(dates)} to {max(dates)}.")
    if args.run or not (args.check or args.search):
        s, g, h, a, b = args.run or (0, 6, 2, 1, 1)
        if not ((s, g, h) in layouts and a in (0, 1) and b in (0, 1)):
            parser.error("use side 0 or 1, truth tables from 0 to 15 and binary inputs")
        replay(s, g, h, a, b, args.suffix, True)


if __name__ == "__main__":
    main()
