"""Replay the physical transition train and the four extra ticks.

The western rail ends in 11111. Other western cells may be arbitrary
for these samples. This checks a compact light cone only, omitting the
much larger queue-clock and alarm installation from the Lean proof.
"""

from research.general.duet_clock.duet_clock import DT, DX, data, segments
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.duet.watch_duet import WORDS
from research.watch.store.watch_store import _back


def outlet(maps, initial=0, extra=0, backend="auto"):
    maps = tuple(maps)
    ticks = 150+DT*len(maps)
    margin = ticks+4
    width = 60+DX*len(maps)+margin+1
    rail = bytes([1])*5+bytes(width-5)
    for head, pulses in reversed(list(segments(maps))):
        rail = head+_back(rail[:width-len(head)], pulses)
    patch = rail[::-1].translate(bytes.maketrans(b"\0\1", b"01")).decode()
    x = Row(patch+f"{data(initial, extra):b}"[::-1], -margin)
    windows = [(150+DT*j, DX*(len(maps)-j)+1, 42)
               for j in range(len(maps)+1)]
    windows.append((ticks+4, 0, 5))
    name, values = sample(x, windows, backend)
    state = initial
    for j, payload in enumerate(values[:-1]):
        if j:
            state = int(maps[j-1][state])
        if int(payload[::-1], 2) != WORDS[state]:
            raise AssertionError("wrong physical state")
    if values[-1] != ("00001" if state & 1 else "00110"):
        raise AssertionError("wrong physical outlet")
    return name, state, values[-1]
