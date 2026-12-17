"""Replay Track.Twin on the binary Track tape, including exponential banks.

The initial word shares repeated frames. The decoder sums token counts on
the same graph. A bank of 2^x copies needs only x doubling operations.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, Result, advance, drain, reduce
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def rows(table):
    """Nine letters per PC in the order of Track.Twin.idOf."""
    validate(table, State(0, 0, 0))

    def row(pc, t):
        op, *args = table[pc]
        axis = 0 if op.endswith("X") else 1
        down = op.startswith("dec")
        mode = ("broadcast" if t >= 4 else "prefix" if down else
                "halt" if op == "halt" else "localStep")

        def out(b):
            dest = 9*(args[int(down and b)] if args else pc)
            if t < 3:
                if down:
                    return (9*pc+4+(2 if t == axis and not b else t),)
                return (dest+t,)*(2 if t == axis else 1)
            if t == 3:
                return (9*pc+7+int(b) if down else dest+3,)
            if t < 7:
                return (dest+t-4,)
            return (dest+3, dest+axis) if b else (dest+3,)

        return Row(mode, t == axis or t == 8, out(False), out(True))

    return tuple(row(q, t) for q in range(len(table)) for t in range(9))


def initial(layout, s):
    """Exact initial Track word. The very first X token alone is a lead."""
    if min(s) < 0 or 9*s.pc+8 >= len(layout.table):
        raise ValueError("invalid configuration")
    builder = Builder(layout.N)

    def block(place):
        return builder.join(builder.run(n) for n in (-place, 1, place-layout.width[place]))

    a = 4+27*s.pc
    lead = block(a+1)
    x = block(a)
    for _ in range(s.x):
        lead = builder.join((lead, x))
        x = builder.join((x, x))
    y = block(a+3)
    for _ in range(s.y):
        y = builder.join((y, y))
    return builder.join((lead, y, block(a+9), x, y, block(2)))


class Snapshot(NamedTuple):
    pc: int
    marker: int
    left: tuple[int, int, int]
    right: tuple[int, int, int]

    def state(self):
        if self.marker != 3:
            raise ValueError("broadcast still pending")
        if self.left[:2] != self.right[:2] or any(n == 0 or n & (n-1) for n in self.left[:2]):
            raise ValueError("bank mismatch or non-power count")
        return State(self.pc, self.left[0].bit_length()-1, self.left[1].bit_length()-1)


def read(layout, root):
    """Read both banks without listing their tokens, checking every frame."""
    def one(x):
        pc, t = divmod(x, 9)
        marker = t if t in (3, 7, 8) else -1
        left = tuple(int(t % 4 == i and marker < 0) for i in range(3))
        return pc, t >= 4, marker, left, (0, 0, 0)

    def join(chunks):
        pc = checked = None
        marker = -1
        left, right = [0]*3, [0]*3
        for chunk in chunks:
            if chunk is None:
                continue
            q, held, sep, a, b = chunk
            if pc is not None and (pc, checked) != (q, held):
                raise ValueError("mixed program labels or phases")
            pc, checked = q, held
            target = left if marker < 0 else right
            for i in range(3):
                target[i] += a[i]
                right[i] += b[i]
            if sep >= 0:
                if marker >= 0:
                    raise ValueError("multiple separators")
                marker = sep
        if pc is not None:
            return pc, checked, marker, tuple(left), tuple(right)

    pc, _, marker, left, right = reduce(layout, root, None, one, join)
    if marker < 0:
        raise ValueError("missing separator")
    return Snapshot(pc, marker, left, right)


def replay(table, state, limit):
    """Yield the decoded state after each raw binary selection."""
    validate(table, state)
    layout = Layout(rows(table))
    w = initial(layout, state)
    sweeps = commands = 0
    yield 0, Result(w, 0, 0), read(layout, w)
    for t in range(1, limit+1):
        w, ds, dc = advance(layout, w)
        sweeps += ds
        commands += dc
        if not w.blocks:
            w, ds, dc = drain(w)
            yield t, Result(w, sweeps+ds, commands+dc), None
            return
        yield t, Result(w, sweeps, commands), read(layout, w)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=2)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--passes", type=int, default=11)
    args = parser.parse_args()
    for tick, result, snapshot in replay(EXAMPLE, State(0, args.x, args.y), args.passes):
        if snapshot is None:
            label = "empty"
        elif snapshot.marker == 3:
            label = snapshot.state()
        else:
            label = "zero="+str(snapshot.marker == 8)
        print(tick, label, "sweeps", result.sweeps, "CTS commands", result.commands)
