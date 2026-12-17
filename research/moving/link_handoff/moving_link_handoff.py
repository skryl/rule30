"""Ordinary Rule 30 replay of a 41-site Canal repair and its one-bit switch."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, CLOCK, PACKET
from research.moving.link.moving_link import locks

FUEL = 0x6DB004057E3F1F3A80B253D17CE74A
PILOT = 0x517CE74A
WEST = "".join(str(c >> 3 & 1) for c in COLUMNS)


def initial(n, send, tail="0"):
    """Phase three through the sender. Only the bit at site 41*n+28 varies."""
    if n < 0:
        raise ValueError("negative distance")
    word = FUEL ^ (int(send) << 27)
    return Row(f"{word:0239b}"[::-1], 41*n+1, WEST, tail)


def replay(n, send, backend="auto", tail="0"):
    d = 41*n
    deadline = 112+129*n
    times = range(max(188, deadline+1))
    mode, rows = sample(initial(n, send, tail), [(t, 0, d+73) for t in times], backend)
    first = next((t for t, s in enumerate(rows) if s[:2] == "01"), None)
    if first != (deadline if send else None):
        raise AssertionError(("arrival", first))
    for t, s in enumerate(rows[:deadline+1]):
        if int(s[0]) != CLOCK >> ((3+n+t) % 13) & 1:
            raise AssertionError(("clock", t))
    if send:
        for j in range(n+1):
            i = d-41*j+1
            if int(rows[112+129*j][i:i+16][::-1], 2) != PACKET:
                raise AssertionError(("packet", j))
    else:
        if int(rows[0][d+1:d+32][::-1], 2) != PILOT:
            raise AssertionError("initial marker")
        if rows[0][d+31] == WEST[-31]:
            raise AssertionError("missing initial fault")
        if rows[53][d+1:d+42][::-1] != WEST[:41]:
            raise AssertionError("repair")
        if int(rows[53][d+42:d+73][::-1], 2) != PILOT:
            raise AssertionError("new marker")
        if (7, int(rows[187][d+42:d+53][::-1], 2)) not in set(locks()):
            raise AssertionError("lock")
    return mode, first


if __name__ == "__main__":
    for distance in (0, 1, 5, 13):
        for trigger in (False, True):
            print(distance, trigger, *replay(distance, trigger))
