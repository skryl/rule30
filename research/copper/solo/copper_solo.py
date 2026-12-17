"""A one-column readout of the externally pulsed B75 meter.

The literal source schedule is evaluated arithmetically from CTS commands.
Only the seven-tick meter light cones below use direct Rule 30 evolution.
"""
from functools import lru_cache

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.clock.track_clock import schedule


WAITS = (0, 4, 3, 4, 2, 1, 1, 2)
BLOCK = 1 << 19
PHASES = (5, 7, 4, 3, 1, 0, 6)
WIDTHS = (8, 10, 10, 10, 9, 10, 11, 10, 11)
WORDS = (131, 112, 536, 515, 352, 472, 1443, 704, 1176)


def pack(tape):
    return "0"*((4-len(tape) % 3) % 3)+"1"+tape


def events(program, word, commands):
    """Return (command, physical time, requested pin) for each high."""
    tape = encode(word)
    scale = 1 << (len(pack(tape))+1)
    period = Board(0, header(program)).P
    start = scale*period*launch(0, tape)+1
    previous = -1
    for j, pulse in enumerate(schedule(program, word, commands)):
        extra = period*(WAITS[j % 8] << (3*j+2))
        tick = start+scale*(pulse.read+extra)
        if tick <= previous+BLOCK+6 or tick % BLOCK != 1:
            raise ArithmeticError("invalid read order or pulse alignment")
        previous = tick
        if pulse.head == "1":
            yield j, tick, tick+BLOCK-1


@lru_cache(maxsize=56)
def vertical(slot, pulse, backend="auto", tail="0"):
    """Ordinary evolution from a pulse or idle panel, suffix unrestricted."""
    phase = PHASES[slot]
    width = WIDTHS[phase]+19
    key = (WORDS[phase] << 19)+(55093 if pulse else 120629)
    row = Row(f"{key:0{width}b}"[::-1], -19, "0", tail)
    mode, bits = sample(row, [(t, 0, 1) for t in (0, 5, 7)], backend)
    return mode, "".join(bits)


def update(stored, word):
    if word.count("1") == 1:
        return stored, False
    hot = word == "110"
    return hot, hot and stored


def reports(stream):
    """Skip proven idle blocks. The initial meter phase is zero."""
    previous, stored = 0, False
    for j, _, date in stream:
        if date <= previous or date % BLOCK:
            raise ValueError("expected increasing aligned pulse dates")
        slot = ((date-previous)//BLOCK) % 7
        _, word = vertical(slot, True)
        stored, fire = update(stored, word)
        if fire:
            yield j, date+7
        previous = date


if __name__ == "__main__":
    for slot in range(7):
        mode, word = vertical(slot, True)
        print(mode, "residue", BLOCK*slot % 7, "pulse", word,
              "idle", vertical(slot, False)[1])
