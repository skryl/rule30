"""Late-register classification, reversible veto and a 392-to-8 handoff."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay
from research.flare.first.flare_first import packed, step

BASE = 0x219F70997A
SITE = 392
MEET = 847
ALARM = 858
WAIT = "00010011110"
RISE = "00010001000"
HELD = "10111111110"


def board(b, east="", right="0"):
    """Supply one digit and leave all sites from 1037 on to the user."""
    if b not in (0, 1):
        raise ValueError("binary input required")
    return install(packed((BASE | (b << SITE)) >> 2, 1035) + east, right)


def panel(b, t):
    """Exact ordinary output at site 2."""
    code = WAIT if b or t < MEET else RISE if t < ALARM else HELD
    return int(code[t % 11])


def aperture(row):
    """Recover the raw row at tick 847 on the cone for site 2 at tick 858."""
    w = sum(row[j] << (j+ALARM-2) for j in range(2-ALARM, 3+ALARM))
    for _ in range(MEET):
        w = step(w)
    return w & ((1 << 23)-1)  # sites -9 to 13


def use(w, u):
    """Replace exactly site 8, then evolve the complete remaining cone."""
    if u not in (0, 1):
        raise ValueError("binary intervention required")
    w ^= ((w >> 17 & 1) ^ u) << 17
    for _ in range(11):
        w = step(w)
    return w & 1


def through(w):
    """Follow sites 0..16, low end first, with the known western input."""
    for j in range(11):
        yield w
        w = step((w << 1) | (j in (7, 9, 10)))
    yield w


def _advance(states):
    """Each outside bit may be chosen again from scratch at every tick."""
    for j in range(11):
        states = {step((w << 1) | (b << 18) | (j in (7, 9, 10))) & 0x1FFFF
                  for w in states for b in (0, 1)}
    return states


def certify():
    """Forward check of the 17-site abstraction used in the backward proof."""
    states = set(range(2, 1 << 17, 4))
    sizes = [len(states)]
    for _ in range(7):
        states = _advance(states)
        sizes.append(len(states))
    if any(w & 4 and not tuple(through(w))[-1] & 4 for w in states):
        raise AssertionError("a high could fall after seven rounds")
    states = _advance(states)
    sizes.append(len(states))
    for w in states:
        z = tuple(through(w))
        code = "".join(str(v >> 2 & 1) for v in z)
        if w & 4:
            if code != HELD + "1":
                raise AssertionError(("held", w))
            continue
        high = bool(w & 16 and not w & 256)
        raw = "".join(str(v >> 3 & 1) for v in z[:-1])
        if (code, raw) != ((RISE+"1", "11110111001") if high
                           else (WAIT+"0", "11110010101")):
            raise AssertionError(("port", w))
        if high and any(tuple(through(w ^ (1 << j)))[-1] & 4 for j in (4, 8)):
            raise AssertionError(("veto", w))
    return tuple(sizes)


def verify(b, east="", right="0", ticks=1210):
    if ticks < ALARM + 3:
        raise ValueError("allow at least 861 ticks")
    x = board(b, east, right)
    a = replay(x, ticks)
    if a.column != "".join(str(panel(b, t)) for t in range(ticks+1)):
        raise AssertionError("ordinary trace")
    dates = tuple(t for t in range(ticks-2) if a.column.startswith("1011", t))
    if dates != (() if b else tuple(range(ALARM, ticks-2, 11))):
        raise AssertionError("all-tick detector")
    w = aperture(x)
    if tuple(w >> (j+9) & 1 for j in (2, 4, 8)) != (0, 1, b):
        raise AssertionError("handoff")
    if tuple(use(w, u) for u in (0, 1)) != (1, 0):
        raise AssertionError("edited handoff")
    return dates


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--ticks", type=int, default=1210)
    a = p.parse_args()
    if a.check:
        print("reachable prefix counts", certify())
    for b in (0, 1):
        print(f"site 392 at 0 = site 8 at 847 = {b}, 1011 starts", verify(b, ticks=a.ticks))
