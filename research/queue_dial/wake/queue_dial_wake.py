"""A distributed one-bit comparison relay and a single rear gauge.

The widths, markers and relay are external. The packed Rule 30 word
evolves without edits. The native replay checks the entire segment on
every tick of the short examples.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import push


@dataclass(frozen=True)
class Visit:
    start: int
    rear: int
    slot: int
    old: int
    departure: int
    contact: int
    new: int
    echo: int
    high: bool
    release: int


def observe(row, program, w, visits, west, stride):
    size = len(row.data)
    rear = 1 << (size-2)
    calibrate = 2*rear
    x = int(cone(row, -west, size)[::-1], 2)
    refs = sum(bit(77+38*(i//2)-i%2) << (west-1-i) for i in range(west))
    mask = (1 << west)-1
    right = sum(1 << i for i in range(1, west, 2))
    upper = lower = markers = sides = relay = cap = 0
    history, decisions = {}, []
    t = 0

    def advance():
        nonlocal t, x, upper, lower, relay, cap
        x = step(x)
        t += 1
        if t <= calibrate or t % stride == 0:
            history[t] = x

        # At logical age s, the upper sites are sampled on one vertical
        # column ending just before tick 1+s. Record the fixed eastern
        # reference once, in the same pass as the initial loading wait.
        i = calibrate-t
        if 0 <= i < size:
            cap |= (x >> west) & (1 << i)
        previous = ((lower >> 1) | ((upper & 1) << (west-1))) & right
        upper = ((upper >> 1) | (1 << (size-1))) & ~((x >> west) ^ cap)

        # Two neighbors on a westbound diagonal. Test the right cell
        # first, then the left, using a single incoming flag.
        match = mask ^ ((x & mask) ^ refs)
        passed = previous & match
        lower = passed | ((passed >> 1) & match)

        # At marked pairs the chosen side starts a fresh pulse stream.
        # Elsewhere the previous pair's pulse advances one stage.
        local = (lower & ~sides) | ((lower << 1) & sides)
        relay = ((relay >> 2) & ~markers) | (local & markers)

    def sweep(width, repeats):
        for _ in range(width*repeats):
            advance()

    def differs(offset):
        if offset >= west:
            raise OutOfView
        history[t] = x
        return bool((x ^ refs) & (1 << (west-1-offset)))

    def seek(pair):
        while True:
            if differs(2*pair):
                return 2*pair
            if differs(2*pair+1):
                return 2*pair+1
            advance()
            pair += 1

    def ticks(pair, pulses, deadline=None):
        here = 1 << (west-1-2*pair)
        while pulses:
            advance()
            if deadline is not None:
                deadline -= 1
                if not deadline:
                    return False
            if relay & here:
                history[t] = x
                pulses -= 1
        return True

    advance()
    sweep(rear, 1)
    m = seek(0)
    sweep(rear, 1)
    rear = push(rear, w, sweep)
    slot = 0
    factor = 1
    for _ in range(visits):
        start = t
        here = 1 << (west-1-2*(m//2))
        markers |= here
        sides = (sides & ~here) | ((m % 2)*here)
        if not ticks(m//2, 2*factor, rear):
            history[t] = x
            return decisions, history, True, t, m, rear
        departure = t
        new = seek(m//2)
        contact = t
        ticks(new//2, 2*factor)
        echo = t
        high = not differs(new)
        if not high:
            ticks(new//2, factor)
        decisions.append(Visit(start, rear, slot, m, departure, contact, new, echo, high, t))
        if high:
            rear = push(rear, program.rules[slot], sweep)
        slot = (slot+1) % len(program.rules)
        factor = 2 if high else 4
        m = new
    history[t] = x
    return decisions, history, False, t, m, rear


def replay(program, w, visits, backend="auto", west=16, stride=1):
    """Validate the physical row, pulse timings, queue states and timeout."""
    if min(visits, west, stride) < 1:
        raise ValueError("expected positive visits, viewport and stride")
    west += west % 2
    row = initial(program, w)
    while True:
        try:
            out = observe(row, program, w, visits, west, stride)
            break
        except OutOfView:
            west *= 2
    decisions, history, alarm, t, m, rear = out
    windows = [(s, s-west, west+len(row.data)) for s in history]
    mode, actual = sample(row, windows, backend)
    if [int(bits[::-1], 2) for bits in actual] != list(history.values()):
        raise AssertionError("native moving window disagrees")
    reference = list(program.states(w, visits))
    h0 = 1 << (len(row.data)-2)
    for n, (d, (slot, v)) in enumerate(zip(decisions, reference[:-1], strict=True)):
        h = h0 << (3*n)
        start = 1+h*(body(v)+2)
        if (d.rear, d.slot, d.start) != (h << (3*len(v)), slot, start+d.old//2):
            raise AssertionError("bad command boundary")
        if d.new <= d.old or (n and d.old != decisions[n-1].new):
            raise AssertionError("broken contact sequence")
        if d.departure != d.start+4*h or d.contact != start+4*h+d.new//2:
            raise AssertionError("incorrect search dates")
        if d.echo != d.contact+4*h or d.high != (v[0] == "1"):
            raise AssertionError("incorrect echo")
        if d.release != d.echo + (0 if d.high else 2*h):
            raise AssertionError("wrong pop duration")
    _, v = reference[-1]
    h = h0 << (3*len(decisions))
    if alarm != (not v and len(decisions) < visits):
        raise AssertionError("incorrect timeout")
    if rear != h << (3*len(v)) or t != 1+h*(body(v)+2)+m//2+(rear if alarm else 0):
        raise AssertionError("bad final state")
    return mode, decisions, alarm, t, len(history)


if __name__ == "__main__":
    for rules, w in [(("",), "00"), (("",), "11"), (("0",), "1"), (("1",), "1")]:
        print(rules, w, *replay(Program(rules), w, 3))
