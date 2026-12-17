"""Finite replay of rank, transport and retry. Full calendars use symbolic sizes."""
from functools import lru_cache

from research.copper.dart.copper_dart import ranks
from research.copper.fuse.copper_fuse import source
from research.copper.twice.copper_twice import age
from research.cyclic.scan_twin.cyclic_scan_twin import control, validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.moving_reel.retry.moving_reel_retry import GATE, PERIOD, READ, SOURCE, code, western
from research.moving_reel.station.moving_reel_station import SENSOR, START
from research.moving_reel.yard.moving_reel_yard import contact
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


def calendar(n):
    """Compare both source prefixes. Never expand the enormous physical row."""
    first, times = [], []
    for v in (0, 1):
        x, _, k, y, end, _ = source(n, v, 1)
        first.append(age(0, x))
        times.append(128*(age(k, y)-first[-1]))
        validate(y[0], str(v), "generated head")
        validate(end is None, bool(v), "source outcome")
    validate(times[0], times[1], "contact time")
    depth = sum(i.bit_length()-1 for i in first)+18*k+3
    length = 4*(times[0]+24+(128 << depth))+100
    return k, times[0], depth, length


@lru_cache(maxsize=4)
def carrier(m, turns, backend):
    tape = western(turns+1, backend)
    # Remove the two minting operations, then insert the approach before the sender.
    tail = word(_evolve(int(tape[::-1], 2), 24), len(tape))[:-37]
    return control((SOURCE, READ)+(contact(1),)*m, tail, backend)


def replay(k, v, delay=128, turns=2, backend="auto"):
    """Tractable rank k+1 with a shortened calendar and genuine rightmost change."""
    if k < 0 or v not in (0, 1) or delay < 0 or turns < 2:
        raise ValueError("invalid rank, value, delay or visit count")
    _, _, east = ranks(k)
    period = 128 << (k+1)
    m = 4*(delay+24)+100
    pin = 23+6*m
    tape = carrier(m, turns, backend)
    target = tape+"10"+str(v)+east
    x = Row(preload(target, delay, (0,), backend), pin-2-len(tape)-delay)
    expected = {(delay, pin-24): code(SOURCE)+"10"+str(v)+east,
                (delay+14, pin-25): code(READ)+str(v)+"111"}
    expected[delay+period, pin+period] = str(1-v)+east
    for j in range(m+1):
        expected[delay+24+10*j, 8+6*(m-j)] = str(v ^ (j % 2))*3
    lead = delay+24+10*m
    alarms, due = [], {}
    for j in range(turns):
        t = lead+PERIOD*j
        packet = "10110" if v else ("01100" if j % 2 else "11100")
        expected[t+13, -4] = code(GATE)+packet
        due[t+1120] = bool(not v and j % 2)
        if due[t+1120]:
            alarms.append(t+1120)
    windows = [(t, i, len(s)) for (t, i), s in expected.items()]
    windows.extend((t, START, len(SPATIAL)) for t in due)
    windows.extend((t, SENSOR, 1) for t in range(lead+17+turns*PERIOD))
    windows.sort()
    name, data = sample(x, windows, backend)
    trace = []
    for (t, i, _), bits in zip(windows, data):
        if i == SENSOR:
            trace.append(bits)
        elif i == START:
            validate(bits == SPATIAL, due[t], ("alarm", t))
        else:
            validate(bits, expected[t, i], (t, i))
    validate(tuple(starts("".join(trace))), tuple(alarms), "column events")
    return name, m, tuple(alarms)


if __name__ == "__main__":
    rank, ticks, depth, length = calendar(0)
    print("command", rank, "tick", ticks, "depth", depth, "length bits", length.bit_length())
    for value in (0, 1):
        print("short replay", value, replay(0, value))
