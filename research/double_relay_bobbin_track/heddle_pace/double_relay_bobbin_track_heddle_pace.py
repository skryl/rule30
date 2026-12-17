"""Pace. Read three digits from variable gaps on Heddle column three."""
from argparse import ArgumentParser
from itertools import product

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay
from research.flare.first.flare_first import packed, step
from research.general.rule30.rule30 import binary

BASE = 0x3D598C9ABB0130EDC9575E4931E
SITES = (11, 17, 25)
WORD = "000000001"
FAR = 0xA79B1D3D598C9ABB0130EDC9575E4931E


def board(v, east="", right="0"):
    """Only sites 11, 17, 25 vary. Leave sites from 106 free."""
    if len(binary(v)) != 3:
        raise ValueError("expected three input bits")
    z = BASE + sum(int(b) << j for j, b in zip(SITES, v))
    return install(packed(z >> 2, 104) + east, right)


def dates(v):
    if len(binary(v)) != 3:
        raise ValueError("expected three input bits")
    t = [3]
    for b in v:
        t.append(t[-1] + (22 if b == "1" else 33))
    return tuple(t)


def signals(column):
    """Slide by one tick with no phase or arrival information."""
    return [j for j in range(len(column)-8) if column.startswith(WORD, j)]


def after_edit(w, u):
    """The origin of the 21-site cone is -7. Replace site 5 alone."""
    if u not in (0, 1):
        raise ValueError("expected one replacement bit")
    w ^= ((w >> 12 & 1) ^ u) << 12
    a = []
    for t in range(11):
        a.append(str(w >> (10-t) & 1))
        w = step(w)
    return "".join(a[2:])


def check(v, east="", right="0", ticks=660):
    x = board(v, east, right)
    starts = dates(v)
    if ticks < starts[-1]+8:
        raise ValueError("include the last complete window")
    raw = replay(x, ticks).raw
    observed = signals(raw)
    if tuple(observed[:4]) != starts:
        raise AssertionError((v, starts, observed))
    if any(not (22 <= u-t <= 55) for t, u in zip(observed, observed[1:])):
        raise AssertionError("gap bounds")
    if ticks-8 >= observed[-1]+55:
        raise AssertionError("contacts stopped")
    z = sum(x[i] << (i+ticks-3) for i in range(3-ticks, 4+ticks))
    visits = {t+20: int(b) for t, b in zip(starts, v)}
    for t in range(starts[-1]-1):
        if t in visits:
            w = (z >> (ticks-t-10)) & ((1 << 21)-1)
            if (w >> 12 & 1) != visits[t]:
                raise AssertionError(("transport", t))
            for u in (0, 1):
                edited = after_edit(w, u)
                if (edited == WORD) != bool(u):
                    raise AssertionError(("one-cell replacement", t, u))
                if u == visits[t] and edited != raw[t+2:t+11]:
                    raise AssertionError(("unaltered continuation", t))
        z = step(z)
    return observed


def certify():
    """Forward counterpart of the 15-site inverse-mask calculation."""
    # Keep sites 3..17. Column 2 repeats the eleven bits of 0x3fd.
    states = set(range(3, 1 << 15, 4))

    def advance(s):
        for j in range(11):
            d = 0x3FD >> j & 1
            s = {step(2*w + d + (u << 16)) & 32767 for w in s for u in (0, 1)}
        return s

    if any(not (w & 12) for w in advance({w for w in states if not w & 12})):
        raise AssertionError("adjacent contacts")
    states = advance(advance(states))
    sizes = []
    for _ in range(5):
        states = {w for w in states if w & 12}
        sizes.append(len(states))
        states = advance(states)
    if states:
        raise AssertionError("five missed contacts")
    return tuple(sizes)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("digits", nargs="?", default="010")
    p.add_argument("--all", action="store_true")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        print("prefix counts after excluding contacts", certify())
    for v in (map("".join, product("01", repeat=3)) if args.all else (args.digits,)):
        d = check(v)
        print(v, "first four windows", d[:4], "generated writes", [t+20 for t in d[:3]])
