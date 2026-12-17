"""Reduced Chime Lead replay. No huge inverse strip is materialized here."""

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import NORMAL
from research.watch_head_canal.chime.watch_head_canal_chime import FLAG, POSITIVE, NEGATIVE, raw, replay
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

LETTERS = ("0000", "0010", "0100")
TAG = "0010" * 2 + "0100"
P = 2048


def span(v):
    return sum((3-2*int(b)) << i for i, b in enumerate(v))


def lead(xs):
    return "".join(LETTERS[int(d)]*3 for d in xs) + TAG


def visible(v):
    return str(int(len(v) <= 1)) + (v[:1] or "0") + v[:4].zfill(4)


def look(a):
    z = POSITIVE if a else NEGATIVE
    rays = [(z ^ walk(z, 2 << i)).bit_length() for i in range(6)]
    slots = {}
    for i in range(64):
        y = walk(z, (26*i) % 128)
        slots["".join(str((y >> (j-1)) & 1) for j in rays)] = i
    assert len(slots) == 64
    return slots


def run(xs, a):
    v = lead(xs)
    k, r = len(v), span(v)
    finish = r + (85 << k)
    stage = P * finish + 896
    size = 40 * stage + 574
    initial = v + str(int(a))
    slots = look(a)
    alerts = []
    previous = -1
    for i in range(k+1):
        current = initial[i:]
        rank = age(i, current) - age(0, initial)
        assert rank == span(v[:i])
        t = P * rank + 26 * slots[visible(current)]
        assert t > previous and t <= stage and "11" not in current
        if NORMAL[t % 13] == 6:
            alerts.append(i)
        previous = t
    assert alerts == [k]
    assert previous == P*r
    if a:
        assert age(k+1, FLAG) - age(0, initial) == finish
        display = P * finish + 26 * slots[visible(FLAG)]
        assert display == stage+170
        alarm = stage + replay().first_loss + 129 * (stage+13)
        assert alarm == 17+13*(217+10*stage)+8
    else:
        assert replay(initial=NEGATIVE).lock == 130
        display = alarm = None
    return k, P*r, stage, size, display, alarm


if __name__ == "__main__":
    raw()
    for xs in ("", "0", "1", "2", "012"):
        for a in (False, True):
            print(repr(xs), int(a), *run(xs, a))
