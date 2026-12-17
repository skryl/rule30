"""Read the Wicket input one round before a release and replay its vetoes."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample

LATE = (0x1fe, 0x2fe, 0x6fe)
SINGLES = (2, 5, 6, 7, 8, 9)
CUTS = (4, 32, 64, 128, 256, 512, 160, 544, 640, 672)


def armed(v):
    return v % 16 == 10 or v % 64 == 62 or v % 128 == 94


def next_low(v):
    """A representative completion. The two sheets check independence of it."""
    for t in range(11):
        v = (2*v+int(bit(1+39*t))) ^ (v | (v >> 1))
    return not (v & 8)


def sheets():
    for active in (True, False):
        group = {v for v in range(2048) if armed(v) and next_low(v) == active}
        for t in range(12):
            yield sum(1 << w for w in group)
            if t == 11:
                if any(bool(v & 8) == active for v in group):
                    raise AssertionError("unresolved suffix")
                break
            west = int(bit(1+39*t))
            group = {((2*x+west) ^ (x | (x >> 1))) % 2048
                     for w in group for x in (w, w+2048)}


def masks():
    return {m for m in range(2048)
            if all(armed(v ^ m) and not next_low(v ^ m) for v in LATE)}


def panel(u, v, right="0"):
    word = 0x95a+32*u+32768*v
    return mounted(f"{word:022b}"[::-1][4:], right=right)


def replay(row, k, backend="auto"):
    """Check a predicted first low at 11k and ten diagnostic masks."""
    if k < 2:
        raise ValueError("a late release requires two preceding visits")
    a = row.start
    due = 11*k+2*a+7
    windows = [(t, 0, a+11) for t in range(due+11)]
    used, data = sample(row, windows, backend)
    stamps = data[0:11*k:11]
    if any(line[a+3] != "1" for line in stamps) or data[11*k][a:a+6] != "011011":
        raise AssertionError("incorrect release date")
    code = int(stamps[-1][a:][::-1], 2)
    if code not in LATE or "".join(line[0] for line in data).find("010")+2 != due:
        raise AssertionError(("unrecognized lead", code, due))
    for m in CUTS:
        flips = [(11*(k-1), a+j) for j in SINGLES if m & (1 << j)]
        _, edited = sample(row, windows, backend, flips=flips)
        if edited[11*k][a+3] != "1" or "010" in "".join(line[0] for line in edited):
            raise AssertionError(("veto", code, m))
    return used, code, due
