"""Delayed steering on an eight-rule Latch input with a stationary alarm.

The first family member is replayable with orbit_fast. All larger members
have the same 17-digit reduction. The contact predicts eventual terminal
entry for the family and precedes all moving command observations.
"""

from argparse import ArgumentParser

from research.general.orbits.orbits import first, sample
from research.quick_library.steer.quick_library_steer import EAST, _program, bits, strip
from research.general.rule30.rule30 import Row
from research.track_chime.vane.track_chime_vane import PAYLOAD, sweep
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack

HEADER = 2167
START = HEADER+5
SENSOR = 73


def layout(m):
    if m < 0:
        raise ValueError("expected a nonnegative family index")
    scale = 1 << (12+612*m)
    waits = 8+2603*(scale//4194304)
    pin = START+14*scale
    marker = pin-1+10*waits
    tick = 11*waits
    arrival = tick+65*((marker+waits)//19-5)
    return scale, waits, pin, marker, tick, arrival


def core(b):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return "11001010010101"+str(int(b))+"00"


def outcome(b):
    p, word = 0, core(b)
    visited = set()
    while (p, word) not in visited:
        if len(word) == 1:
            return True
        visited.add((p, word))
        p, word = sweep(p, word)
    return False


def digits(b):
    """Render the first pair including inverse corrections in skipped positions."""
    scale, waits, pin, marker, _, _ = layout(0)
    selected = core(b)
    command = strip(-548*waits, 548*waits)+bits(EAST, 32) if b else _program(waits)
    word = (strip(START, marker-548*waits-START)+command+
            "0"*(START+17*scale-marker-32))
    if word[::scale] != selected or int(word[pin-START]) != b:
        raise AssertionError("incorrect selection")
    return word


def install(b):
    word = digits(b)
    source = initial(latch(PAYLOAD), pack(word))
    if not source.data.startswith("10001"+word):
        raise AssertionError("Uniform prefix")
    return Row(source.data, HEADER, left=strip(HEADER-137, 137)[::-1])


def contact(backend="auto"):
    """Compare the full possible difference cone when the marker turns."""
    _, waits, pin, marker, tick, _ = layout(0)
    left = marker-461*waits-tick
    windows = [(11*i, marker+i, 32) for i in range(waits)]
    windows.append((tick, left, pin+tick-left+1))
    end_rows = []
    for b in (0, 1):
        engine, values = sample(install(b), windows, backend)
        if values[:-1] != [bits(EAST, 32)]*waits:
            raise AssertionError("unexpected early direction")
        end_rows.append(values[-1])
    if end_rows[0][:-1] != end_rows[1][:-1] or [s[-1] for s in end_rows] != ["0", "1"]:
        raise AssertionError("contact must change precisely one site")
    return engine, tick, pin+tick


def replay(b, *, toggle=False, backend="auto"):
    """Check every tick through the first possible five-zero match."""
    _, _, pin, _, tick, arrival = layout(0)
    finish = arrival+47
    flip = (tick, pin+tick) if toggle else None
    engine, t = first(install(b), "00000", finish, backend, site=SENSOR, vertical=True, flip=flip)
    if t != (finish if outcome(b ^ toggle) else None):
        raise AssertionError(("station", b, toggle, t))
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="include both intervention controls")
    options = cli.parse_args()
    print("engine, contact tick and site", contact(), flush=True)
    for bit in (0, 1):
        print("input", bit, "selected", core(bit), "terminal", outcome(bit), flush=True)
        print("raw engine and first five-zero completion", replay(bit), flush=True)
        if options.full:
            print("after contact flip", replay(bit, toggle=True), flush=True)
