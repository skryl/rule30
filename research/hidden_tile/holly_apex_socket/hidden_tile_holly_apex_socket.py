"""Four independent initial sites load a stationary Bobbin or NAND register."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_bank.hidden_tile_holly_apex_bank import PERIOD, PHASE, TAPS, next_value, west
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE, supply as leave
from research.tag_relay_apex.bridge.tag_relay_sixteen_switch import act, supply as switch

LAND = (65849,)+(431285,)*15
STEM = (0, 3, 1, 6, 10, 7, 5, 4, 8, 9, 11, 14, 2, 15, 13, 12)
PINS = (1954, 1955, 1958, 1961)
DELAY = 4714
ADAPTER = ("S"*15+"A"+"S"*5+"A"+"S"*10+"DSA"+"S"*3+"AASC"+"S"*6+"C"+"S"*7,)


def stamp(value):
    if value not in range(16):
        raise ValueError("expected four bits")
    return 16968+sum(((value >> j) & 1) << (x-1954) for j, x in enumerate(PINS))


def certificates():
    """Regenerate the sixteen 208-tick Lean paths with an arbitrary east."""
    patch = int(load(LAND, "", "python")[::-1], 2)
    z, pairs = patch, []
    for _ in range(208):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    clock = sum(x << (2*t) for t, x in enumerate(pairs))
    paths = []
    for v, i in enumerate(STEM):
        data = patch | (stamp(v) << 304)
        out, width, path = _certificate(data, 304+26, pairs)
        shell = words()[0][i]
        if width < len(shell) or word(out % (1 << len(shell)), len(shell)) != shell:
            raise AssertionError(("capture", v, width, out))
        if ARRIVE[act(ADAPTER[0], i)] != PHASE[v]:
            raise AssertionError(("adapter", v))
        paths.append(path)
    return patch, clock, paths


@lru_cache(maxsize=8)
def prefix(control, rounds, backend):
    y = west((control,)*(rounds+1), backend)
    z = load(LAND, switch(ADAPTER, leave(y, backend), backend), backend)
    if len(z) != len(y)+DELAY+1954:
        raise AssertionError("incorrect wire length")
    return z


def board(value, control="shift", rounds=4, *, right="110010", backend="auto"):
    if control not in PERIOD or rounds < 0:
        raise ValueError("choose shift or gate with nonnegative round count")
    y = prefix(control, rounds, backend)
    return Row(y+word(stamp(value), 26), 1954-len(y), right=right)


def replay(value, control="shift", rounds=4, *, right="110010", backend="auto"):
    """No edits. Verify the input pins, capture, conversion and all later samples."""
    x = board(value, control, rounds, right=right, backend=backend)
    want = [(0, 1954, word(stamp(value), 26)), (208, 1858, words()[0][STEM[value]])]
    j = act(ADAPTER[0], STEM[value])
    want.append((4271, 170, words()[0][j]))
    path = [value]
    for k in range(rounds+1):
        t, v = DELAY+PERIOD[control]*k, path[-1]
        i = PHASE[v]
        want.append((t, 0, word(PHASES[i], WIDTHS[i])))
        bits = word(v, 4)+str(1-(v & 1))
        want.extend((t+663, site, b) for site, b in zip(TAPS, bits, strict=True))
        if k < rounds:
            path.append(next_value(v, control))
    engine, got = sample(x, [(t, j, len(w)) for t, j, w in want], backend)
    for (t, j, bits), seen in zip(want, got, strict=True):
        if bits != seen:
            raise AssertionError((value, control, t, j, bits, seen))
    return engine, path


if __name__ == "__main__":
    for op in PERIOD:
        for v in range(16):
            name, states = replay(v, op)
            print(name, op, " → ".join(word(u, 4) for u in states), flush=True)
