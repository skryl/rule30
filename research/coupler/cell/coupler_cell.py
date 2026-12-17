"""Replay reloads and the first high at a fixed Wicket station."""

from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample

SHORT = (0x12b9aa, 0x42a1aa, 0x1c2d9aa, 0xf7279aa, 0x4b5d1aa)
BOARD = 0x106e32ff2043c3c3da694c431526e72fbb28de5a22af0f41aa


def board(seed, n=0):
    if seed % 1024 != 0x1aa:
        raise ValueError("the station requires 0x1aa")
    return mounted(f"{seed:b}"[::-1][4:], n=n)


def replay(row, until, backend="auto"):
    """Read the actual first event, then run a separate diagnostic veto."""
    a = row.start
    windows = [(t, 0, a+17) for t in range(until+1)]
    used, lines = sample(row, windows, backend)
    high = None
    for t in range(0, until-22, 22):
        check = int(lines[t][a:a+11][::-1], 2)
        if check == 0x5aa:
            high = t
            break
        if check != 0x1aa or int(lines[t+11][a:a+12][::-1], 2) != 0x88a:
            raise AssertionError(("failed reload", t, check))
    if high is None:
        raise ValueError("no high inside the supplied window")
    hit = next(t for t in range(0, until+1, 11) if lines[t][a+3] == "0")
    if lines[hit][a:a+6] != "011011" or hit-high not in (44, 55):
        raise AssertionError(("unexpected branch", hit, high))
    step, width, expected = ((11, 17, 0x1f48a) if hit-high == 44 else (22, 15, 0x4b8a))
    if int(lines[high+step][a:a+width][::-1], 2) != expected:
        raise AssertionError("different release prefix")
    first = "".join(line[0] for line in lines).find("010")+2
    if first != hit+2*a+7:
        raise AssertionError(("arrival", first, hit))
    _, changed = sample(row, windows[:high+2*a+73], backend, flip=(high, a+10))
    if len(changed) < high+2*a+73:
        raise ValueError("increase the horizon for the veto test")
    if "010" in "".join(line[0] for line in changed):
        raise AssertionError("report after veto")
    return used, high//22, hit, first
