"""Packed replay of the marked eight-phase two-high source.

The replay follows selector sweeps, charging the padded literal CTS
command count. It does not simulate Rule 30 at the resulting Walker dates.
"""
from argparse import ArgumentParser

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.latch import double_relay_bobbin_track_latch_layout as base
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, Result, initial as body, source_bit


class Layout(base.Layout):
    """Keep the old projections and add the right-edge read positions."""

    def bit(self, i):
        if not 0 <= i < self.N:
            raise IndexError(i)
        if i % (4*self.B) == 2*self.B:
            return 1
        return super().bit(i)

    def literal(self, limit=10_000_000):
        bits = bytearray(super().literal(limit), "ascii")
        bits[2*self.B::4*self.B] = b"1"*(self.N//(4*self.B))
        return bits.decode()

    def pick(self, m, z):
        if (m, z) in ((8*self.B, 2*self.B), (16*self.B, 4*self.B)):
            return (self.N//m,)
        return super().pick(m, z)

    def prior_ones(self, m, z):
        # The mask covers 2, 6, 10 and 14 times B per 16B period.
        # The existing after lane already sets the 6B residue high.
        return super().prior_ones(m, z) + sum(
            self.N//(16*self.B) for i in (2, 10, 14) if (i*self.B) % m == z)

    @property
    def lengths(self):
        return (20, 20, 24, 24, 20, 16*(self.N-1)+20, 0, 0)

    def rule_bit(self, phase, i):
        if not 0 <= phase < 8 or not 0 <= i < self.lengths[phase]:
            raise IndexError((phase, i))
        if phase == 5:
            mark = 16*(self.N-1)
            if i >= mark:
                return int(i == mark+6)
            return int(i % 16 == 2+self.bit(i//16))
        return int(i == (2, 3, 16, 17, 6)[phase])


def enclose(layout, body):
    b = Builder(layout.N)
    return b.join((base.panel(layout, body), b.run(1)))


def initial(layout, letters):
    return enclose(layout, body(layout, letters))


def marker(layout, root):
    """The final letter retained just before the substitution sweep."""
    if not root.bits:
        raise ValueError("empty word")
    i = root.bits-(root.bits & -root.bits)
    return source_bit(layout, root, 8*i+1)


def advance(layout, root):
    """Advance a selection. The padded cost is 44 per X plus 16 per extra Y."""
    word, sweeps, cost = base.advance(layout, root)
    n = root.bits
    for _ in range(sweeps):
        cost += 2*n
        n = (n+1)//2
    return Result(word, sweeps, 2*cost)


def settle(root):
    word, sweeps, cost = base.settle(root)
    return Result(word, sweeps, 44*(cost//20))


def script(table, state, limit):
    """Finite prefix of the fixed interpreter, with no outcome in its input."""
    deck.validate(table, state)
    layout = Layout(deck.rows())
    counts = state.x, state.y, state.pc
    root = enclose(layout, deck.initial(layout, 0, counts, deck.tape(table)))
    sweeps = commands = 0
    yield 0, Result(root, 0, 0)
    for tick in range(1, limit+1):
        root, ds, dc = advance(layout, root)
        sweeps += ds
        commands += dc
        if not root.blocks:
            root, ds, dc = settle(root)
            yield tick, Result(root, sweeps+ds, commands+dc)
            return
        yield tick, Result(root, sweeps, commands)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=8)
    args = parser.parse_args()
    layout = Layout(deck.rows())
    print("eight lengths", layout.lengths)
    for table in ((("halt",),), (("incX", 0),)):
        print(table)
        for tick, result in script(table, deck.State(0, 0, 0), args.limit):
            print(tick, "banks", result.word.blocks, "last retained bit",
                  marker(layout, result.word), "commands", result.commands)


if __name__ == "__main__":
    main()
