"""Recreate the clipped windows for the two-stage Canal link.

The Lean kernel verifies the supplied rows and every successor, including
the two possible eastern continuations on every tick.
"""
from research.watch_head_canal.overview.watch_head_canal import CLOCK

BASE = 0xbdeb5e8faf8a94b3e9b253d17ce74a
LATE = BASE ^ (1 << 92)
PAYLOAD = 0xa0f68c117ce74a


def stages(start, width, ticks, free=False):
    states = {start % (1 << width)}
    if free:
        states.add(next(iter(states)) ^ (1 << width))
        width += 1
    for t in range(ticks+1):
        fixed = width-6
        mask = (1 << fixed)-1
        prefix = min(states) & mask
        assert all((x & mask) == prefix for x in states)
        yield fixed, prefix, sorted(x >> fixed for x in states)
        if t == ticks:
            break
        b = CLOCK >> ((3+t) % 13) & 1
        assert b or all(x % 2 == 0 for x in states)
        successors = {((2*y+b) ^ (y | y >> 1)) % (1 << width)
                      for x in states for y in (x, x+(1 << width))}
        first = min(successors)
        changes = 0
        for y in successors:
            changes |= first ^ y
        if changes:
            width = min(width, (changes & -changes).bit_length()+5)
        states = {x % (1 << width) for x in successors}


def table(name, args):
    rows = []
    for n, v, suffixes in stages(*args):
        tail = ",".join(map(str, suffixes))
        rows.append(f"⟨{n},{v:#x},[{tail}]⟩")
    return (f"def {name} : Stage := {rows[0]}\n"
            f"def {name}Path : List Stage :=\n  ["+",\n   ".join(rows[1:])+"]\n")


if __name__ == "__main__":
    print(table("transit", (LATE, 115, 53, True)))
    print(table("echo", (PAYLOAD, 56, 112)))
    print(table("front", (BASE ^ (1 << 27), 48, 112)))
    print(table("idle", (BASE, 106, 187, True)))
    print(table("stop", (PAYLOAD ^ (1 << 30), 56, 108)))
