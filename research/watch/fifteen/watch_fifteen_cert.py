"""Rebuild the finite covers checked in WatchFifteenCycle.lean.

Run without arguments to compare all 693 witnesses with the source.
Pass --print to show the generated header values and certificate rows.
This search is outside the proof. Lean checks the product independently.
"""

from research import REPO_ROOT
import argparse
from pathlib import Path
import re

from research.watch.fifteen.watch_fifteen import BLOCK, CLOCK, SLOW, pack
from research.general.watched.watched import tick

PASSES = (5, 7, 7, 7, 7, 7, 7, 9, 7, 7, 7)


def images(words, n, c):
    """Overapproximate every unseen bit. Keep at most 100 possible words."""
    m = 1 << n
    out = {tick(c, y) % m for x in words for y in (x, x+m)}
    while len(out) > 100:
        n -= 1
        m //= 2
        out = {y % m for y in out}
    return out, n


def headers():
    words, n = {SLOW}, 29
    data = {}
    for visit in range(22):
        phase = (7 + visit) % 11
        if visit >= 11:
            data[phase] = words, n
        n += 15
        words = {pack(1, x) for x in words}
        for c in CLOCK * PASSES[phase]:
            words, n = images(words, n, c)
    assert data[7] == (words, n)
    return [data[i] for i in range(11)]


def mask(n):
    return (1 << n) - 1


def collapse(entries):
    """Remove redundant prefixes. Replace two sibling prefixes by their parent."""
    result = {}
    for n, x in sorted(set(entries)):
        if not any(x & mask(m) in words for m, words in result.items()):
            result.setdefault(n, set()).add(x)
    for n in range(max(result), 0, -1):
        if n not in result:
            continue
        words = result[n]
        high = 1 << (n-1)
        common = {x for x in words if x < high and x+high in words}
        if common:
            words.difference_update(common, {x+high for x in common})
            result.setdefault(n-1, set()).update(common)
    return {n: words for n, words in result.items() if words}


def entries(cover):
    return [(n, x) for n in sorted(cover) for x in sorted(cover[n])]


def unpad(cover):
    assert all(n >= 15 and x % 32768 == BLOCK for n, x in entries(cover))
    return collapse((n-15, x >> 15) for n, x in entries(cover))


def successor(rows, i):
    _, j, _, cover = rows[(i+1) % len(rows)]
    return cover if j else unpad(cover)


def shorter(cover, target, c):
    """Broaden a prefix only if all its successors still enter the target."""
    def accepted(n, x):
        if n < 1 or (not c and x & 1):
            return False
        y = tick(c, x)
        if any(m < n and y & mask(m) in words for m, words in target.items()):
            return True
        if n > max(target):
            return False
        return accepted(n+1, x) and accepted(n+1, x+(1 << n))

    def restrict(n, x):
        assert accepted(n, x)
        while n > 1 and accepted(n-1, x & mask(n-1)):
            n -= 1
        return n, x & mask(n)

    return collapse(restrict(n, x) for n, x in entries(cover))


def close_cycle():
    rows = []
    for phase, (words, n) in enumerate(headers()):
        n += 15
        words = {pack(1, x) for x in words}
        for j, c in enumerate(CLOCK * PASSES[phase]):
            rows.append((phase, j, c, collapse((n, x) for x in words)))
            words, n = images(words, n, c)
    for _ in range(2):
        for i in reversed(range(len(rows))):
            phase, j, c, source = rows[i]
            rows[i] = phase, j, c, shorter(source, successor(rows, i), c)
    return rows


def encode(cover):
    items = entries(cover)
    assert len(items) < 32
    assert all(0 < n < 58 and 0 <= x < 1 << n for n, x in items)
    return len(items) + sum((n + 64*x) << (6+64*i) for i, (n, x) in enumerate(items))


def witness(source, target, c):
    items = entries(target)

    def split(n, x, depth):
        assert depth > 0 and (c or not x & 1)
        y = tick(c, x)
        for j, (m, z) in enumerate(items):
            if m < n and y & mask(m) == z:
                return [j+1]
        return [0] + split(n+1, x, depth-1) + split(n+1, x+(1 << n), depth-1)

    digits = [d for n, x in reversed(entries(source)) for d in split(n, x, 12)]
    return sum(d << (5*i) for i, d in enumerate(digits))


def literals(rows):
    for _, j, _, source in rows:
        if j == 0:
            yield encode(unpad(source))
    for i, (_, _, c, source) in enumerate(rows):
        target = successor(rows, i)
        yield encode(target)
        yield witness(source, target, c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", dest="emit")
    args = parser.parse_args()
    rows = close_cycle()
    generated = list(literals(rows))
    if args.emit:
        for value in generated:
            print(hex(value))
        return
    path = REPO_ROOT.joinpath("Rule30") / "WatchFifteenCycle.lean"
    values = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", path.read_text())]
    if values != generated:
        raise SystemExit("certificate mismatch")
    print(f"verified 11 covers and {len(rows)} witness rows")


if __name__ == "__main__":
    main()
