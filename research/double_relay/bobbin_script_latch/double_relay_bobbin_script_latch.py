"""Recurring stop signal from high phases of the original eight-appendant shape.

The literal reader consumes every ordinary command. For giant binary
words the packed replay uses the proven grouping of X and middle
regions and checks each selection interval against the binary simulator.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.double_relay.bobbin_script_boot import double_relay_bobbin_script_boot as boot
from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import advance, source_bit
from research.two_ray.overview.two_ray import State


class Reader:
    """Two booleans and a saturated counter. Only a high changes this state."""
    def __init__(self, height):
        self.height = height
        self.seen = self.previous = False
        self.gap = 0

    def pop(self, phase):
        if phase % 4 >= 2:
            self.seen = False
        elif not self.seen:
            self.seen = True
            if phase >= 4:
                long = self.gap == self.height+4
                self.gap = 0
                pulse = self.previous and long
                self.previous = long
                return pulse
            self.gap = min(self.height+5, self.gap+1)
        return False

    def literal(self, bits):
        """One head test per command. The first command has phase zero."""
        return [i for i, high in enumerate(bits) if high and self.pop(i % 8)]

    def compressed(self, length, first):
        """Read a block from its exact binary length, starting at phase zero.

        Each paired generation begins with an X region and ends with a
        nonempty middle region. Only the first high of either region changes
        the reader. Halving preserves the leading binary digit. The final
        substitution uses the upper four phases.
        """
        if length <= 0 or self.seen:
            raise ValueError("expected a nonempty binary selection boundary")
        offset = sweeps = 0
        upper = False
        while True:
            pulse = self.pop(4*upper+first)
            self.pop(4*upper+2)  # either middle residue resets seen
            sweeps += 1
            if upper:
                if length % 2 != 1:
                    raise ValueError("substitution must return to phase zero")
                return sweeps, offset+first if pulse else None
            if pulse:
                raise AssertionError("ordinary halving emitted a pulse")
            offset += 20*length
            upper = length % 2 == 1
            length = (length+1)//2


def rows(compact=False):
    """Redirect only the ordinary stopping letters to a separator broadcast."""
    table = deck.rows(boot.PROGRAM if compact else deck.PROGRAM)
    return tuple(Row("broadcast", i % 27 == 12, (i,), (i,))
                 if row.kind == "halt" else row for i, row in enumerate(table))


class Checkpoint(NamedTuple):
    block: int
    sweeps: int
    commands: int
    pulse: int | None
    pc: int


def replay(table, state, limit, compact=False):
    """Simulation with a single loaded word, including after a stop signal."""
    layout = Layout(rows(compact))
    if compact:
        word = deck.initial(layout, 18, (0, 0, 0), boot.script(table, state))
    else:
        bits = deck.tape(table)
        if not 0 <= state.pc < len(table):
            raise ValueError("invalid starting label")
        word = deck.initial(layout, 0, (state.x, state.y, state.pc), bits)
    reader = Reader(layout.B.bit_length()-2)
    commands = 0
    for i in range(1, limit+1):
        sweeps, pulse = reader.compressed(word.bits, source_bit(layout, word, 1))
        if pulse is not None:
            pulse += commands
        word, ds, dc = advance(layout, word)
        if not word.blocks or ds != sweeps:
            raise AssertionError("selection did not agree with the reader")
        commands += dc
        yield Checkpoint(i, ds, commands, pulse, deck.read(layout, word).pc)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fork", choices=("stop", "grow"))
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--passes", type=int, default=9)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    args = parser.parse_args()
    table = deck.fork(args.fork == "grow") if args.fork else (("halt",),)
    start = State(3 if args.fork else 0, args.x, args.y)
    for result in replay(table, start, args.passes, args.compact):
        print(result.block, "sweeps", result.sweeps, "next label", result.pc,
              "hit at "+str(result.pulse) if result.pulse is not None else "quiet")
