"""Diagnostic replay of old OR contacts influencing fresh writes."""
from __future__ import annotations

from research.bobbin.relay.bobbin_relay_rail import (
    LIMIT, PERMS, REGISTER, STATES, compile_prefix, fill, sweep,
)
from research.bobbin.relay.bobbin_relay_rail_stack import (
    ENCODE, Frame, extract, program, ray,
)
from research.bobbin.relay.bobbin_relay_shadow import move, previous

GATE = 0xE3CCFD7EE
WIRE = (4, 0, 3, 1)


def scans(x: int, count: int, width: int) -> int:
    for _ in range(count):
        x, _ = previous(x, width)
    return x


def branch(u: int, v: int, word: str, *, flip: bool = False):
    """The separate gate instruction and its replay after len(word)-1 updates."""
    if not word:
        raise ValueError("need at least one instruction following the OR")
    n = 36*len(word)
    stock = fill(fill(fill(compile_prefix(word), 0), 1), 2) & ((1 << n)-1)
    x = REGISTER[WIRE[2*u+v]] | (GATE << 36) | (stock << 72)
    width = n+72
    x = scans(x, 3*len(word), width)
    x = move(x, 3*(len(word)-1))
    assert extract(x, 40) == (u, v, 0)
    x = move(x, 1)
    gate = x >> 42 & 1
    assert gate == (u | v)
    if flip:
        x ^= 1 << 42
    x = scans(x, 1+3*len(word), width)
    a = 1 if gate ^ flip else 3
    for b in map(int, word):
        a = PERMS[b][a]
    block = x >> (width-36) & LIMIT
    result = (block >> 4 & 1, block >> 15 & 1, block >> 16 & 1)
    assert result == (a % 2 == 0, a == 4, a >= 2)
    return a


def reenter(frames: list[Frame], index: int, initial=(0, 0)):
    """Change one old OR contact after the penultimate register update.

    The final frame is the fresh pair. The returned bits come from two
    separate copies of the same tape, one ordinary and one edited.
    """
    n = len(frames)-1
    if not 0 <= index < n or frames[index][2]:
        raise ValueError("choose a prior OR frame")
    a, b = initial
    word = "".join(map(program, frames))
    x = REGISTER[ENCODE[2*a+b]] | (compile_prefix(word) << 36)
    depth = 14*n+5
    width = 36*(depth+2)
    x = scans(x, 3*depth, width)
    wait = 42*(n-1-index)+39
    x = move(x, wait)
    p, q, op = extract(x, ray(index, 0))
    assert op == 0
    pos = 36*(14*index+6)+16
    assert (x >> pos) & 1 == (p | q)
    r = ray(n, frames[n][2])
    ordinary, changed = [extract(scans(x ^ (v << pos), wait+3, width), r)
                         for v in (0, 1)]
    for u, v, _ in frames:
        a ^= u
        b ^= v
    assert ordinary == (a, b, frames[n][2])
    assert changed == (a ^ 1, b ^ 1, frames[n][2])
    return wait, p | q, ordinary, changed


def main():
    frames = [(1, 1, 0), (1, 1, 0), (1, 0, 0), (0, 1, 1)]
    for j in range(len(frames)-1):
        t, bit, ordinary, changed = reenter(frames, j)
        print(f"+{t}  old {j}  OR {bit}  fresh {ordinary}  changed {changed}")
    word = "01011011"
    for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
        a = branch(u, v, word)
        c = branch(u, v, word, flip=True)
        assert a in STATES and c in STATES and a != c
        print(f"gate {u} OR {v}  next new state {a}  changed {c}")


if __name__ == "__main__":
    main()
