"""Probe one fixed-offset command in each true-half Track sweep.

This is an external moving observer. Symbolic replay follows actual binary
lengths and program bits, without executing a separate controller.
"""

from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import advance, source_bit


class Probe(NamedTuple):
    sweep: int
    command: int
    head: int
    address: int

    @property
    def contact(self):
        return 1-self.head


def probe(layout, tape, sweeps=0, commands=0):
    """From one packed sweep boundary to its selected raw phase-5 head."""
    n = tape.bits
    if not n or not tape.blocks:
        raise ValueError("no packed controller pass")
    while n % 2 == 0:
        commands += 20*n
        n //= 2
        sweeps += 1
    if n % 4 != 1:
        raise ValueError("wrong selector alignment")
    commands += 20*n
    sweeps += 1
    cell = 2*(16*layout.B+1)+1
    commands += 8*cell+1
    # All preceding sweeps take even positions. Their composed action
    # maps the generated cell back to the following old binary index.
    address = cell*2*(tape.bits//n)
    return Probe(sweeps, commands, source_bit(layout, tape, 8*address+1), address)


def sequence(layout, tape, passes):
    sweeps = commands = 0
    for _ in range(passes):
        if not tape.blocks:
            break
        yield probe(layout, tape, sweeps, commands)
        tape, ds, dc = advance(layout, tape)
        sweeps += ds
        commands += dc
