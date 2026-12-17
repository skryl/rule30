"""Replay finite delivery banks with fixed, common period-101 and blank exteriors."""
from functools import lru_cache

from research.copper.dart.copper_dart import ranks
from research.cyclic.scan_shuttle.cyclic_scan_shuttle import FINAL, PAIRS, RISE, flight, instruction
from research.cyclic.scan_twin.cyclic_scan_twin import commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.hidden_tile.holly_nine.hidden_tile_holly_nine import SEND as ISSUE
from research.moving_reel.retry.moving_reel_retry import GATE, MAPPING, PERIOD, READ, SEND, SOURCE, code
from research.moving_reel.short.moving_reel_short import HORIZONTAL, INDEX, SENSOR, VERTICAL
from research.moving_reel.station.moving_reel_station import CODE, FORWARD, PROMOTE, ROTATE, SETTLE
from research.moving_reel.yard.moving_reel_yard import contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WEST = "".join(str(stock(-j)) for j in range(101))


def geometry(delay, k):
    """Delay and last packet index determine the installation size."""
    if delay < 0 or k < 0:
        raise ValueError("delay and last packet index must be nonnegative")
    base = 4*(delay+24)+100
    m = base + 2*((5*((delay+1144+10*base+PERIOD*k+74) % 101)) % 101)
    release = delay+1144+10*m+PERIOD*k
    cut = -928-51*(release//5)-(0, 22, 29, 34, 38)[release % 5]
    return m, release, cut-cut % 101


@lru_cache(maxsize=4)
def carrier(delay, k, backend):
    """Reconstruct all cells through the guaranteed western boundary."""
    m, release, edge = geometry(delay, k)
    width = -864-release-edge+303
    y = "".join(str(stock(13+i)) for i in range(-width, -24))+word(0xbbab41, 24)
    y = load(ISSUE, preload(y, 640, (0,), backend)+"0"*1280, backend)
    keys = instruction(tuple(CODE[z] for z in table(MAPPING)))
    for j in range(k+1):
        if j:
            y = flight(120, control((SETTLE, SEND, GATE), y, backend), backend)
        y = control((RISE, ROTATE, ROTATE), y, backend)
        y = preload(y, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
        y = control((FORWARD, PROMOTE, *commands(keys)), y, backend)
    y = control((SOURCE, READ)+(contact(1),)*m+(SEND, GATE), y, backend)
    validate(21+6*m-len(y)-delay, edge+1-303, "finite support")
    return y


def prepare(rank, v, delay, k, backend):
    if rank < 0 or v not in (0, 1):
        raise ValueError("invalid rank or bit")
    _, _, east = ranks(rank)
    _, _, edge = geometry(delay, k)
    tape = carrier(delay, k, backend)
    data = preload(tape+"10"+str(v)+east, delay, (0,), backend)
    validate(data[:303], "".join(str(stock(j)) for j in range(edge-302, edge+1)), "western stock")
    return Row(data[303:], edge+1, WEST), east


def replay(v, rank=0, delay=128, k=1, backend="auto", *, diagnostic=False):
    """Small physical ranks and short delays, with the complete western extension."""
    row, east = prepare(rank, v, delay, k, backend)
    m, release, _ = geometry(delay, k)
    pin = 23+6*m
    period = 128 << (rank+1)
    runup = delay+24+10*m
    original = v
    if diagnostic:
        v = 1-v
    expected = {(delay, pin-24): code(SOURCE)+"10"+str(original)+east,
                (delay+period, pin+period): str(1-v)+east,
                (delay+14, pin-25): code(READ)+str(v)+"111",
                (release, -887): word(0xbbab41, 24)}
    for j in range(m+1):
        expected[delay+24+10*j, 8+6*(m-j)] = str(v ^ (j % 2))*3
    for j in range(k+1):
        packet = "10110" if v else ("01100" if j % 2 else "11100")
        expected[runup+j*PERIOD+13, -4] = code(GATE)+packet
    expected[release, -1888] = "".join(str(stock(1684+j)) for j in range(-1888, -887))
    horizon = release+2500
    windows = [(t, INDEX, len(HORIZONTAL)) for t in range(horizon+10)]
    windows.extend((t, j, len(s)) for (t, j), s in expected.items())
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=(delay, pin) if diagnostic else None)
    band = []
    for (t, j, _), s in zip(windows, raw):
        if j == INDEX:
            band.append(s)
        else:
            validate(s, expected[t, j], (t, j))
    column = "".join(s[SENSOR-INDEX] for s in band)
    horizontal = tuple(t for t in range(horizon) if band[t] == HORIZONTAL)
    vertical = tuple(t for t in range(horizon) if column.startswith(VERTICAL, t))
    accepted = () if v else tuple(runup+1602+j*PERIOD for j in range(1, k+1, 2))
    validate(horizontal, accepted, "spatial")
    validate(vertical, accepted, "temporal")
    return mode, len(row.data), accepted


if __name__ == "__main__":
    for value in (0, 1):
        print(value, replay(value))
