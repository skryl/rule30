"""Two physical crossings from live 0110 generations.

The command calendar and source can be inspected at arbitrary depths.
The finite replay reconstructs the first two generations' actual moving
rank bank, checks the entire long flight on a closed prefix and uses two
return links. Full preimages and the infinite verdict are Lean results.
"""
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.queue_dial.fold.queue_dial_fold import arrival
from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.parity.queue_veto_parity import walk
from research.queue_veto.wire.queue_veto_wire import age, body
from research.general.rule30.rule30 import Program, Row

FLAG, IDLE = "0110", "0001"
PROGRAM = Program(("", FLAG, FLAG, IDLE))
PERIOD = 512


def source(n, b):
    """Return second-copy command, early and late times, late tape."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative depth and a bit")
    raw = "0100" if b else IDLE
    initial = age(0, raw)
    j = (4 << (n+1))+2
    spent = 0
    for i, (phase, tape) in enumerate(PROGRAM.states(raw, j)):
        if not tape or not b and FLAG in tape:
            raise AssertionError("halted or false marker")
        if spent+initial != age(i, tape):
            raise AssertionError("incorrect age")
        if i == 5:
            early = PERIOD*spent
            if tape != ("110" if b else "001"):
                raise AssertionError("missing old pair")
        if i >= 4 and i & (i-1) == 0:
            if tape != (FLAG*(i//4) if b else IDLE):
                raise AssertionError("failed whole-train regeneration")
        if i == j:
            if int(tape[0]) != b:
                raise AssertionError("missing regenerated head")
            return j, early, PERIOD*spent, tape
        emit = PROGRAM.rules[phase] if tape[0] == "1" else ""
        spent += ((1 if tape[0] == "1" else 3) << i)+(body(emit) << (i+1+len(tape)))
    raise AssertionError("no appointment")


@lru_cache(maxsize=2)
def build(b):
    """Calculate each real gap by stepping the closed eastern interval."""
    j, early, late, tape = source(0, b)
    base = int("".join(PROGRAM.rules)[::-1] + wall(4)[:128], 2)
    period = PERIOD << 6
    tap = (walk(base, period) ^ base).bit_length()-1
    if tap-128 != -28:
        raise AssertionError("wrong first rank")
    state = base >> tap
    gaps = []
    for value in [b, b]+[0]*(j-7):
        # Search under the live rank. An interior difference certifies
        # the exact rightmost one on the full infinite half-line.
        lane = ((state & ~1) | value) << 128
        period *= 2
        delta = lane ^ walk(lane, period)
        if not delta:
            raise AssertionError("widen the check")
        distance = 128-(delta.bit_length()-1)
        if distance < 1:
            raise AssertionError("invalid rank order")
        state = lane >> (128-distance)
        gaps.append(distance)
    if gaps[0] != 3 or (state ^ walk(state, period)) != 1:
        raise AssertionError("bad dyadic return")
    price = age(5, "110" if b else "001")
    calibration = PERIOD*((7 << j)-price)
    state ^= walk(state, calibration % (2*period)) & 1
    elapsed = late-early
    # The last rank complements every period. All cells farther east
    # return, so the entire closed interval returns after two periods.
    current = walk(state, elapsed % (2*period))
    if current & 1 != int(tape[0]):
        raise AssertionError("the evolved head has the wrong polarity")
    return state, current, tuple(gaps), early, late


def replay(b, backend="auto", *, veto=False):
    """Check the physical old loss, repeated-site flight and receiver."""
    state, current, gaps, early, late = build(b)
    right = sum(gaps)
    row = Row(f"{state:b}"[::-1])
    mode, got = sample(row, [(0, right-4, 5), (1, right-3, 3),
                             (2, right-2, 1)], backend)
    _, rescued = sample(row, [(2, right-2, 1)], backend, flip=(0, right-3))
    if got != [f"0{b}00{b}", str(b)*3, "0"] or rescued != [str(b)]:
        raise AssertionError((got, rescued))
    current ^= int(veto)
    crossing = late-early-right+2
    flight = late+1
    if not 0 < crossing < flight or arrival(current, crossing) & 1 != (b ^ veto):
        raise AssertionError("later departure did not cross the old site")
    # The counterpropagating low-neighbor electrode first meets the
    # front on the final tick. It can change only that low endpoint.
    tip = arrival(current, flight) ^ 1
    if tip & 1 == (b ^ veto):
        raise AssertionError("bad inverter")
    result = respond(f"{tip >> 1:0359b}"[::-1], tip & 1, backend)
    return mode, got, crossing, result[1:]


if __name__ == "__main__":
    for label in (0, 1):
        print(label, "gaps, early, late", build(label)[2:])
        for edit in (False, True):
            print("veto" if edit else "ordinary", *replay(label, veto=edit))
