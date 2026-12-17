"""First joint zero of two independently reloading counters in Rule 30."""
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction
from research.general.orbits.orbits import cone
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import latch, physical
from research.two_reach.sparse.two_reach_sparse import ROTATE, patch


def table(a, b):
    """a+b+4 ordinary Minsky labels, starting at 0 and halting at 3."""
    if min(a, b) < 0:
        raise ValueError("negative reload")
    result = [Instruction("decX", 1, 2), Instruction("decY", 0, 3+a+b if b else 0),
              Instruction("decY", 3+a if a else 0, 3), Instruction("halt")]
    for kind, steps in (("incX", a), ("incY", b)):
        result.extend(Instruction(kind, len(result)-1 if i else 0) for i in range(steps))
    return tuple(result)


def due(a, x, n):
    """Output of one clock. No information about the other operand."""
    if min(a, x, n) < 0:
        raise ValueError("negative reload, initial value or index")
    return x <= n and (n-x) % (a+1) == 0


def horizon(a, b, x, y, *, reserve=False):
    if min(a, b, x, y) < 0:
        raise ValueError("expected nonnegative inputs")
    return max(0, x-a, y-b)+(1+int(reserve))*(a+1)*(b+1)


def periodic(prefix, cycle):
    """Build a periodic input with a finite exception prefix."""
    if not cycle or any(b not in (0, 1) for u in (prefix, cycle) for b in u):
        raise ValueError("expected a Boolean prefix and a nonempty Boolean cycle")
    return lambda i: prefix[i] if i < len(prefix) else cycle[(i-len(prefix)) % len(cycle)]


def script(f, g, n):
    if n < 0:
        raise ValueError("negative count")
    return tuple(w for i in range(n) for w in (latch(False, f(i)), latch(True, g(i))))


def program(a, b, x, y, *, reserve=False):
    n = horizon(a, b, x, y, reserve=reserve)
    return script(lambda i: due(a, x, i), lambda i: due(b, y, i), n)


def install(ops):
    return patch(tuple(q for w in ops for q in (w, ROTATE)))


class Report(NamedTuple):
    x: tuple[int, ...]
    y: tuple[int, ...]
    packets: tuple[int, ...]
    hits: tuple[int, ...]


def replay(row, n, *, flip=None, tail=260):
    """Sample every ordinary tick, optionally toggling one raw literal.

    Literal 2*i is X, 2*i+1 is Y. Wires are recorded before the toggle,
    and the marker is observed after it, including on the toggle tick.
    """
    if min(n, tail) < 0 or (flip is not None and flip not in range(2*n)):
        raise ValueError("invalid horizon or literal")
    end = 52*n+tail
    lo = -4-6*end//13-end
    z = int(cone(row, lo, 8+end)[::-1], 2)
    packets, wires, hits = [], [], []
    for t in range(end+1):
        pos = -(6*t//13)-lo-t
        if t <= 52*n and t % 52 == 0:
            packets.append(PACKETS.index((z >> pos) & 255))
        if t < 52*n and t % 26 == 0:
            wires.append((z >> (pos-1)) & 1)
            if t//26 == flip:
                z ^= 1 << (pos-1)
        if ((z >> (pos-4)) & 4095) == 2857:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Report(tuple(wires[::2]), tuple(wires[1::2]), tuple(packets), tuple(hits))


def stationary(ops, *, flip=None):
    """The compact stationary implementation uses a checked shorter delay."""
    return physical(ops, 4, flip=flip)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    for name in ("a", "b", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--reserve", action="store_true")
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    word = program(args.a, args.b, args.x, args.y, reserve=args.reserve)
    row = install(word)
    print(len(word)//2, "clock visits,", len(row.data), "sites")
    print(replay(row, len(word)//2, flip=args.flip))
