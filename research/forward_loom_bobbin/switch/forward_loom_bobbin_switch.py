"""A generated X/Y slot launches either arbitrary Bobbin continuation.

The launch check and the n preceding updates execute every original
binary command. The two continuations may have different lengths.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import natural, timer
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import key
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import sweep
from research.forward_loom_bobbin.release.forward_loom_bobbin_release import REVERSE, raw, renew_timer

# For each branch encode output digits 2,3 respectively.
PACKETS = (
    ("111122211122111211202111221222211122221002121112112221112222110211121",
     "1111222111221112112021112021222211122221102211121"),
    ("111122211122111211202111221222122111211221112000222110211122202112112112111222211211121",
     "11112221112202110002121102111220002222122221112221211211222112111222211211121"),
)


def banks(x, y, cursors, packets):
    return "".join(packets[b][int(r)-2] for b, w in enumerate((x, y))
                   for r in key(cursors[b], *scan(0, w)))


def program(x, y):
    return banks(x, y, (2, 2), PACKETS)


def parts(n, x, y, bit):
    if not isinstance(bit, int) or bit not in (0, 1):
        raise ValueError("expected a selector bit")
    side = timer(n)
    code = program(x, y)
    if n % 2:
        code = code.translate(REVERSE)
    return (raw(side.fill(1)), raw(code), (X, Y)[bit],
            (X, Y)[n % 2]+raw(side.fill(4)))


def install(n, x, y, bit):
    return "".join(parts(n, x, y, bit))


class Reading(NamedTuple):
    tick: int
    command: int
    bit: int


class Trace(NamedTuple):
    rows: tuple[Reading, ...]
    tick: int
    queue: str


def resume(q, t, target):
    """Check the selected FIFO, then compare raw queues one full sweep later."""
    if scan(t, "".join(q)) != scan(0, target):
        raise AssertionError("selected FIFO mismatch")
    t = sweep(q, t)
    fresh = deque(target)
    first = sweep(fresh, 0)
    if t % 5 != first % 5 or q != fresh:
        raise AssertionError("selected binary continuation mismatch")
    return t


def replay(n, x, y, bit, replace=None):
    """Return the first exact binary copy after the selected input's first sweep."""
    left, code, slot, right = parts(n, x, y, bit)
    q = deque(left+code+slot+right)
    if replace is not None:
        at, new = replace
        natural(at)
        if at > n or not isinstance(new, int) or new not in (0, 1):
            raise ValueError("expected a bit and a sweep at or before the deadline")
    t = 0
    rows = []
    for m in range(n+1):
        d = len(left)+len(code)
        if (t+d) % 5 or "".join(q[d+i] for i in range(5)) != (X, Y)[bit]:
            raise AssertionError("wrong operand phase or slot")
        if replace is not None and m == at:
            bit = new
            q[d+1], q[d+2] = (X, Y)[bit][1:3]
        rows.append(Reading(t, t+d+2, int(q[d+2])))
        t = sweep(q, t)
        left = renew_timer(left)
        bit = 1-bit
    for _ in range(7):
        t = sweep(q, t)
    target = (x, y)[rows[-1].bit]
    t = resume(q, t, target)
    return Trace(tuple(rows), t, "".join(q))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("x", help="binary destination on X")
    parser.add_argument("y", help="binary destination on Y")
    parser.add_argument("--replace", type=int, nargs=2, metavar=("SWEEP", "BIT"))
    args = parser.parse_args()
    trace = replay(args.n, args.x, args.y, args.bit, args.replace)
    for row in trace.rows:
        print(row)
    print(f"tick {trace.tick}, phase {trace.tick % 5}, queue {trace.queue!r}")
