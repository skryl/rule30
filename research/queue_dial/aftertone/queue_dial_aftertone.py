"""Same-angle opposite trains on one ordinary Rule 30 orbit."""
from research.general.orbits.orbits import sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.quadrant.queue_dial_quadrant import plan, replay
from research.general.rule30.rule30 import Program


def check(modulus=48, width=128, backend="auto"):
    """A generated zero on a one-rule table. Compare each contact and a lookback."""
    program = Program(("0",))
    row = initial(program, "1")
    s = plan(row, 1)
    mode, head, start, end, times, skip = replay(program, "1", 1, backend=backend)
    if modulus < 1 or width < 2:
        raise ValueError("need positive modulus and width at least two")
    d = modulus
    while d % 2 == 0:
        d //= 2
    delta = 286*d*s.unit
    if delta % modulus or times[-1]+delta >= end or times[0] <= skip+11:
        raise ValueError("modulus outside this finite test")
    periods = sorted({t-skip-u for t in times for u in (0, 1, 2, 11)})
    windows = sorted({(t+shift, s.ray+t+shift, width) for t in periods for shift in (0, delta)})
    _, words = sample(row, windows, mode)
    data = {t: value for (t, _, _), value in zip(windows, words)}
    for t in periods:
        if data[t][0] == data[t+delta][0] or data[t][1:] != data[t+delta][1:]:
            raise AssertionError("bad eastern copy")
    for t in times:
        if not start < t < t+delta < end or (38+s.ray+40*(t+delta)) % 143 != 92:
            raise AssertionError("phase mismatch")
        if int(data[t-skip][0]) != head or head != 0:
            raise AssertionError("wrong bit")
    return mode, modulus, delta, len(times), len(periods), width


if __name__ == "__main__":
    print(*check())
