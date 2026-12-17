"""Raw common-west diagnostics for the Dovetail limit construction.

The moving examples use small live sources and exact short clock bands.
The separate one-hop fixture permits either eastern bit behind any delay.
No repeated universal calendar is expanded here.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.meet.double_relay_bobbin_track_meet import _west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track_chime.courier.track_chime_courier import MARK, PINS, SITE, prepare


def _advance(z, ticks):
    for _ in range(ticks):
        z ^= (z >> 1) | (z >> 2)
    return z


def tile(stop, supply, east):
    """Put one marker beyond the committed western prefix."""
    if stop < 0:
        raise ValueError("negative horizon")
    if len(binary(supply)) > 922+stop:
        raise ValueError("supply exceeds its protected interval")
    return Row("1"+supply.rjust(922+stop, "0")+binary(east), -885-stop)


def fresh(row, period):
    """Check the light cone of the western witness by ordinary Rule 30."""
    if period < 1:
        raise ValueError("positive period required")
    target = row.start-period
    _, result = sample(row, [(0, row.start-2*period, 1), (period, target, 1)], "python")
    return tuple(result)


@dataclass(frozen=True)
class Command:
    rank: int
    tick: int
    site: int
    tap: int
    raw: int


def command(row, period, rank, current):
    """Trace the recovered Reader appointment for a known current FIFO.

    The complete recurrence period of the finite tap band is checked,
    allowing exact skipping even at a long appointment.
    """
    if period < 1 or rank < 0 or not binary(current):
        raise ValueError("invalid clock or command")
    t = period << (3*rank+1)
    # Descend only until a change is found. The fresh western marker
    # gives an unconditional bound if the shorter searches fail.
    floor = row.start-2*t
    lower = 38
    chunk = 16
    while True:
        z = int("".join(str(row[i]) for i in range(row.start+len(row.data)-1,
                                                  lower-1, -1)) or "0", 2)
        delta = z ^ _advance(z, t)
        if delta:
            tap = lower+delta.bit_length()-1
            if tap >= 38:
                raise ValueError("invalid header period")
            band = z >> (tap-lower)
            break
        if lower == floor:
            raise AssertionError("missing marker")
        lower = max(floor, 38-chunk)
        chunk *= 2
    if _advance(band, t) != band ^ 1:
        raise AssertionError("uncertified period")
    distance = 38-tap
    count = 105 if row[tap] else 70
    advance = body(current)+4+2*count+140*distance
    tick = (period*advance) << (3*rank)
    raw = _advance(band, tick % (2*t)) & 1
    return Command(rank, tick, tap+tick, tap, raw)


PROGRAM = Program(("10", "01"))


def miniature(word):
    """Four actual moving commands. Both starts use the same west."""
    if word not in ("01", "11"):
        raise ValueError("expected 01 or 11")
    row = tile(0, "010110101001101", word)
    return tuple(command(row, 4, i, w) for i, (_, w) in enumerate(PROGRAM.states(word, 3)))


@lru_cache(maxsize=4)
def _supply(delay, backend):
    target = prepare(1, 0, backend)+"0110"
    return _west(0, delay, target)


def fixture(bit, delay=181, east="", backend="auto"):
    """Use exactly one western mask for the two values and every suffix."""
    if bit not in (0, 1) or delay < 0:
        raise ValueError("expected a bit and a nonnegative delay")
    west = _supply(delay, backend)
    stop = delay+64360+482+36181+68144+3286
    edge = -885-stop
    cut = edge+1-(165-delay-len(west))
    if cut < 0:
        raise AssertionError("insufficient finite preparation")
    return Row("1"+west[cut:]+"0"*(2*delay)+str(bit)+binary(east), edge)


@dataclass(frozen=True)
class Trace:
    source: int
    arrival: int
    launch: str
    receipt: str
    matches: tuple


def replay(bit, delay=181, east="", *, flip=None, backend="auto"):
    if flip not in (None, 163, 165):
        raise ValueError("edit permit 163 or data 165")
    row = fixture(bit, delay, east, backend)
    arrival = delay+64360
    windows = [arrival+482+36181+68144*m for m in range(2)]
    readings = [(0, 165+delay, 1), (delay, 161, 5), (arrival, 160, 5)]
    readings.extend((date+i, SITE, 1) for date in windows for i in tuple(range(7))+PINS)
    _, values = sample(row, readings, backend, flip=(delay, flip) if flip else None)
    source, launch, receipt = values[:3]
    suffix = "".join(values[3:])
    hits = tuple(t for j, t in enumerate(windows) if suffix[j*16:j*16+16] == MARK+"1"*9)
    expected = 0 if flip == 163 else bit ^ (flip == 165)
    if source != str(bit) or launch != "0110"+source or receipt != f"0110{expected}":
        raise AssertionError((source, launch, receipt))
    if hits != (tuple(windows) if expected else ()):
        raise AssertionError("wrong retry pulse")
    return Trace(165+delay, arrival, launch, receipt, hits)


if __name__ == "__main__":
    for w in ("01", "11"):
        print(w, miniature(w))
    for b in range(2):
        print(replay(b))
        print("after intervention", replay(b, flip=165))
