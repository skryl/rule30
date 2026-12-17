"""Two physical bits, generated NAND, subsequent complementary read."""

from research.coupler.flute.coupler_flute import DRIVER, level, note, prepare, reports
from research.general.orbits.orbits import sample


def key(r, s):
    if r not in (0, 1) or s not in (0, 1):
        raise ValueError("expected two bits")
    return 0x54C9C + (r << 12) + ((1-s) << 9)


def install(r, s, tail="0"):
    return prepare(f"{key(r, s):019b}"[::-1][1:], tail)


def advance(frontier, width, t):
    mask = (1 << width)-1
    left = DRIVER >> (t % 16) & 1
    return {((2*q+left) ^ (q | q >> 1 | b << (width-1))) & mask
            for q in frontier for b in (0, 1)}


def basin():
    """Greatest 13-cell invariant inside the level-one inputs."""
    candidates = set(range(0, 8192, 16))
    sizes = [len(candidates)]
    while True:
        target = candidates
        for t in reversed(range(16)):
            left = DRIVER >> t & 1
            previous = set()
            for q in range(8192):
                y = ((2*q+left) ^ (q | q >> 1)) % 8192
                if y in target and (q >= 4096 or y ^ 4096 in target):
                    previous.add(q)
            target = previous
        candidates = candidates.intersection(target)
        if sizes[-1] == len(candidates):
            return sizes, candidates
        sizes.append(len(candidates))


def certify(lock, r, s, edit=False):
    """Check all exterior histories until reaching the closed basin."""
    if edit and not r:
        raise ValueError("feedback test requires the first input high")
    active = (not (r and s)) ^ edit
    expected = (4, 0) if active else (4, 4, 0)
    states = {key(r, s)}
    for k, v in enumerate(expected):
        if k == 1 and edit:
            states = {q ^ 2 for q in states}
        seen = {level(f"{q % 64:06b}"[::-1][1:]) for q in states}
        if seen != {v}:
            raise AssertionError((r, s, edit, k, seen))
        for t in range(16):
            states = advance(states, 19, t)
    if not all(q % 8192 in lock for q in states):
        raise AssertionError("missed invariant")
    return expected


def replay(r, s, tail="0", rounds=10, backend="auto", *, edit=False):
    """Pass a single-cell diagnostic to the native orbit runner if requested."""
    if rounds < 3 or (edit and not r):
        raise ValueError("use three or more rounds, and first input high for edits")
    row = install(r, s, tail)
    used, lines = sample(row, [(t, -1, 3) for t in range(16*rounds)], backend,
                         flip=(16, 1) if edit else None)
    active = (not (r and s)) ^ edit
    values = [4, 0] if active else [4, 4, 0]
    values.extend([1]*(rounds-len(values)))
    if "".join(line[1] for line in lines) != "".join(map(note, values)):
        raise AssertionError((r, s, edit, "temporal output"))
    # The runner samples tick 16 before the optional edit.
    if int(lines[16][2]) != (not (r and s)) or int(lines[32][2]) != (not active):
        raise AssertionError((r, s, edit, "sensor pair"))
    times = reports(lines)
    if times != [28 if active else 44]:
        raise AssertionError((r, s, edit, times))
    return used, values, times[0]
