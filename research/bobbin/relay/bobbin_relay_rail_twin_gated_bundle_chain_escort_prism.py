"""Two synchronous Rule 30 sensors driven by one finite table.

The arithmetic examples skip homogeneous runs and supply synthetic bits.
Only replay() constructs real rows and samples actual Rule 30 cells.
"""

from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell import (
    LANES, decode, film, marker, rates,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_orbit import _prefix
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

L = 24686
W = 543348
DIMENSION = 10886526


class Control(NamedTuple):
    mode: str
    slot: int
    carry: int


class Pair(NamedTuple):
    tick: int
    left: int
    right: int


def offset(mode):
    return (31665, 46413) if mode == "gate" else (0, 45410)


INITIAL = (Control("gate", 0, L-1), Pair(31665, 46413, 0))


def dispatch(d, mode, k, raw):
    """Use x alone except at a guard. A pair is written far then near."""
    beta, charge, stride = rates(d)
    p = 1008000*d
    if mode == "gate":
        if len(raw) != 2:
            raise ValueError("two adjacent bits required")
        if raw[1] == "0":
            return None
        if raw[0] == "0":
            return "wait", 1, stride+1, L*(stride+1)-42
        if k == 0:
            r = 21*beta-charge
            return "gate", 0, r, L*r+charge//2
        return "gate", k, 21-k, L*(21-k)+k
    if raw not in ("0", "1"):
        raise ValueError("one bit required")
    if mode == "wait":
        if raw == "1":
            return "back", 0, 1, L-2
        if k < 18:
            return "wait", k+1, 1, L-2
        return "wait", 1, stride-17, L*(stride-17)-6
    if mode == "back":
        if raw == "1":
            return "back", 0, 1, L-2
        return "hear", 1, 6*p, L*6*p
    if mode != "hear":
        raise ValueError("unknown mode")
    if raw == "1":
        return "hear", (k+1)%6, 6*p, L*6*p
    h = (6, 2, 3, 18, 12, 6)[k]
    skip = 2*(stride-20)
    r = (21-h)*skip-6*p*k
    return "gate", h, r, L*r+h*skip


def carry_step(ctrl, target):
    """Calculate a bounded displacement using control alone."""
    mode, k, r, t = target
    extra, phase = divmod(ctrl.carry+2*t-(L-1)*r, L)
    t0, a0 = offset(ctrl.mode)
    t1, a1 = offset(mode)
    m = Pair(15*t+t1-t0, W*r+a1-a0, W*extra)
    if m.tick < 1 or min(m.left, m.right) < 0 or max(m.left, m.right) > 2*m.tick:
        raise RuntimeError("motion outside the forward cone")
    return Control(mode, k, phase), m


def decision(d, ctrl, bits):
    """No positions, dates or access to the other arm."""
    choice = dispatch(d, ctrl.mode, ctrl.slot, bits)
    if choice is None:
        return None
    return carry_step(ctrl, choice)


def sensor(ctrl, pair):
    tick, left, right = pair
    width = 2 if ctrl.mode == "gate" else 1
    arm = right if ctrl.mode == "back" else left
    return tick, 408+tick-arm+1-width, width


def moved(pair, change):
    ctrl, m = change
    return ctrl, Pair(pair.tick+m.tick, pair.left+m.left, pair.right+m.right)


def read(d, sample_cell, state=INITIAL):
    """Generator of physical observation states up to the halt bit."""
    ctrl, pair = state
    while True:
        value = sample_cell(sensor(ctrl, pair))
        yield ctrl, pair, value
        transition = decision(d, ctrl, value)
        if transition is None:
            return
        ctrl, pair = moved(pair, transition)


def picture(mode, slot, r, t):
    """Absolute-coordinate specification used only by tests."""
    f, rem = divmod(2*t-(L-1)*r+L-1, L)
    t0, a = offset(mode)
    return Control(mode, slot, rem), Pair(15*t+t0, W*r+a, W*f)


def route(d, triples):
    """Arithmetic checks with exact skip-ahead on constant stretches.

    triples contains (old argument, new argument, direction). The source
    supplies the expected pulses; no Rule 30 data are inferred here.
    """
    beta, charge, stride = rates(d)
    p = 1008000*d
    if not triples or d%10886526:
        raise ValueError("unaligned table")
    initial = triples[0][0]
    i = initial//21
    if initial%147 != 21:
        raise ValueError("input is not padded")
    c = charge*i//2
    ctrl, pair = INITIAL

    def take(bits):
        nonlocal ctrl, pair
        ctrl, pair = moved(pair, decision(d, ctrl, bits))

    def jump(mode, slot, r, t):
        nonlocal ctrl, pair
        if r:
            ctrl, pair = moved(pair, carry_step(ctrl, (mode, slot, r, t)))

    def compare(mode, slot, r, t):
        if (ctrl, pair) != picture(mode, slot, r, t):
            raise RuntimeError("arm displacement mismatch")

    take("11")
    delta = (21*beta-charge)*(i-1)
    jump("gate", 0, delta, L*delta+charge//2*(i-1))
    lane = 0
    value = initial
    for j, n, h in triples:
        if value != j or n%147 != 21 or h not in LANES:
            raise ValueError("not a consecutive padded run")
        f = beta*j-2*c
        compare("gate", lane, f, L*f+c)
        a = 42*d//h
        q, r = divmod(j, d)
        delay = marker(d, r, a, n-a*q)[1]
        if decode(d, (f+stride*delay+h)%charge) != (r, delay, h):
            raise RuntimeError("wrong programmed mark")
        take("01")
        for _ in range(18):
            take("0")
        if delay <= 1:
            raise ValueError("expected long wait")
        jump("wait", 1, stride*(delay-2), (L*stride-40)*(delay-2))
        for k in range(1, h+1):
            take(str(int(k == h)))
        turn = 2*(stride-20)*h*n-2*c
        end = (L-1)*turn-c
        distance = turn-(f+stride*delay+h+1)
        compare("back", 0, turn-distance, end-(L-2)*distance)
        jump("back", 0, distance-2, (L-2)*(distance-2))
        for gap in (2, 1):
            compare("back", 0, turn-gap, end-(L-2)*gap)
            take("1")
        compare("back", 0, turn, end)
        if pair.left-pair.right <= 40000000*d*j:
            raise RuntimeError("inside repeated stock margin")
        if L*(pair.right//W)+c != end:
            raise RuntimeError("wrong raw zero")
        take("0")
        for k in range(1, h%7):
            marker_at = (turn+6*p*k)%charge
            label, rank, _ = decode(d, marker_at)
            if rank or not label%7:
                raise RuntimeError("receiver did not reach a dummy label")
            take(str(int(label%7 != 1)))
        lane = ctrl.slot
        if lane != h:
            raise RuntimeError("wrong branch")
        take("11")
        count = 2*(stride-20)*(n-1)-1
        jump("gate", h, (21-h)*count, (L*(21-h)+h)*count)
        value = n
    r = beta*value-2*c
    compare("gate", lane, r, L*r+c)
    if decision(d, ctrl, "10") is not None:
        raise RuntimeError("missing final stop")
    return pair


def patch(n):
    """Shortened loader with the same front count and zero rear."""
    k = max(0, (n-534+131)//132)
    return _prefix(0, k, 0, 22*k+10, 154*k+634-n)


def replay(backend="auto"):
    """A two-candidate return on a three-frame test fixture.
    Compare two initial counts. The second arm remains on its ray.
    """
    r = 2
    c = (L-r)//2
    t = (L-1)*r-c
    before = picture("back", 0, r-1, t-(L-2))
    after = picture("back", 0, r, t)
    if moved(before[1], decision(DIMENSION, before[0], "1")) != after:
        raise RuntimeError("incorrect reflected motion")
    primary = (after[1].tick, 408+after[1].tick-after[1].left, 1)
    tests = [sensor(*before), sensor(*after), primary]
    result = []
    for extra in (0, 1):
        row = Row(patch(c+extra), 408, film(3, (0, 0, 1)))
        name, bits = sample(row, tests, backend)
        if bits != ["1", str(extra), "1"]:
            raise RuntimeError("wrong secondary cue or primary witness")
        out, _ = decision(DIMENSION, after[0], bits[1])
        result.append(("".join(bits), out.mode))
    return name, after[1].tick, after[1].left-after[1].right, result


if __name__ == "__main__":
    print(replay())
