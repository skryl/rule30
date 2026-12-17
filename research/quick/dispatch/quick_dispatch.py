"""Search or replay the two-input, two-output dispatch programs."""

from research import REPO_ROOT
import argparse
from pathlib import Path
import re

SOURCE = REPO_ROOT.joinpath("Rule30") / "QuickDispatchData.lean"
CODES = tuple(int(v, 16) for v in re.findall(r"=> 0x([a-f0-9]{60})", SOURCE.read_text()))
assert len(CODES) == 16

# Low bits first. The clock starts at phase four.
LABELS = (0xD0, 0xB4, 0x78, 0x1C)
CLOCK = 0x54  # 00101010 at sites -6 through 1


def word(program, a, b, suffix=0):
    return 13 | (a << 1) | (b << 4) | (program << 5) | (suffix << 125)


def table(g, h):
    return (CODES[h] >> (15*g)) & 32767


def first(x):
    """Fast search using the right word and the checked clock."""
    for d in range(3):
        x = (2*x+1) ^ (x | (x >> 1))
    if x & 1:
        return None
    x = (2*x) ^ (x | (x >> 1))
    if x & 7 not in (0, 3, 7):
        return None
    for _ in range(15):
        x = (2*x+1) ^ (x | (x >> 1))
        if x & 255 in LABELS:
            return LABELS.index(x & 255)
        for d in range(7):
            x = (2*x+int(d != 6)) ^ (x | (x >> 1))
    return None


def search():
    found = {}
    for p in range(32768):
        g = h = 0
        for k in range(4):
            z = first(word(p, k & 1, k >> 1))
            if z is None:
                break
            g |= (z & 1) << k
            h |= (z >> 1) << k
        else:
            found.setdefault((g, h), p)
    assert len(found) == 256
    assert all(found[g, h] == table(g, h) for g in range(16) for h in range(16))
    print("All 256 entries are the first successful programs in this search.")


def left(j):
    return ((0x7D >> j) & 1) if j < 8 else int((j - 8) % 7 != 1)


def replay(g, h, a, b, suffix=0, ticks=256):
    x = word(table(g, h), a, b, suffix)
    origin = ticks + 7
    row = (x << (origin+1)) | sum(left(j) << (origin-j) for j in range(origin+1))
    issued, tags, active, rows = [], [], [], []
    for t in range(ticks + 1):
        bits = (row >> (origin - 6)) & 0x7FFF
        rows.append(bits)
        if bits & 255 == CLOCK:
            assert t % 8 == 5 and bits >> 8 & 1 == 0
            z = bits >> 9 & 3
            active.append((t, int(z != 3)))
            if bits >> 11 & 1:
                issued.append(t)
            if bits >> 7 in LABELS:
                tags.append((t, z & 1, z >> 1))
        row ^= (row >> 1) | (row >> 2)
        origin -= 1
    assert active[0][0] == (5 if a else 13)
    for j, (t, result) in enumerate(active):
        d = 8 if result else 16
        if t + 7 <= ticks:
            assert rows[t+6] >> 6 & 7 == result << 2
            assert rows[t+7] >> 7 & 3 == 3*result
        if t + d <= ticks:
            assert active[j+1][0] == t+d
        else:
            assert j == len(active)-1
    for t in range(5, ticks-63, 8):
        assert any(t <= r <= t+64 for r in issued)
    t, p, q = tags[0]
    assert t <= 117 and p == (g >> (a+2*b) & 1) and q == (h >> (a+2*b) & 1)
    return t, p, q, active, tags


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--run", type=int, nargs=4, metavar=("G", "H", "A", "B"))
    parser.add_argument("--suffix", type=lambda x: int(x, 0), default=0)
    args = parser.parse_args()
    if args.suffix < 0:
        parser.error("the suffix must be nonnegative")
    if args.search:
        search()
    if args.check:
        dates = [replay(g, h, k & 1, k >> 1, args.suffix)[0]
                 for h in range(16) for g in range(16) for k in range(4)]
        print(f"Checked {len(dates)} runs. First tags range from tick {min(dates)} to {max(dates)}.")
    if args.run or not (args.search or args.check):
        g, h, a, b = args.run or (6, 14, 0, 1)
        if not (0 <= g < 16 and 0 <= h < 16 and a in (0, 1) and b in (0, 1)):
            parser.error("use truth tables from 0 to 15 and binary inputs")
        t, p, q, active, tags = replay(g, h, a, b, args.suffix)
        print(f"program {hex(table(g, h))}, first tag at {t}, operands {p} {q}")
        print(f"register at {t+7} holds {1-p*q}, next instruction at {t+8+8*p*q}")
        print("instruction times", [d for d, _ in active])
        print("all tags through tick 256", tags)


if __name__ == "__main__":
    main()
