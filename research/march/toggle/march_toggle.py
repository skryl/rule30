"""Replay a periodic two-input program with a reversible conditional command."""

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.march_duo.moving_reel_march_duo import HIDDEN, KEEP, PAIR, EMIT, FIRST, layer, prepend
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(program, a, b, turns, delay, *, finite=False, full=False, masks=None):
    """Build the required cone. A full finite tape uses the fixed exterior."""
    if not program or turns < 0 or delay < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("supply a nonempty program, two bits and nonnegative counts")
    if masks is not None and (not finite or len(masks) != turns or set(masks) - {"0", "1"}):
        raise ValueError("supply one binary mask per finite round")
    if full and not finite:
        raise ValueError("the fixed exterior requires a finite program")
    tick = 52+(748+52*delay)*turns
    shift = 26+(343+26*delay)*turns
    width = shift+(32 if full else 1)*tick
    gates = [int(g, 16) for g in program]
    final = [(0x35cf344, 9, 0x20833)]+[KEEP]*4
    before = [FIRST, EMIT[12]]+[KEEP]*5+[FIRST]
    if finite:
        phase = 252+39*tick-shift
        west = bytearray(bit(phase-1-i) for i in range(width))
        count = turns
    else:
        west = bytearray()
        count = 1+width//(362+26*delay)
    # With a mask the second diagonal read is 11 for all four inputs.
    # The last nine arm bits, including bit 12, come from that ray.
    for i in reversed(range(count)):
        west = prepend(final, west)[9:]
        v = int(masks[i]) if masks else 0
        before[-1] = (0x20421c0, 0x1b9, 0x1f39c3f) if v else FIRST
        for edge in (v, 0):
            m = n = edge
            for j, last in enumerate(west):
                m, n = last ^ (m | n), m
                west[j] = m
        west = layer(gates[i % len(gates)], delay, prepend(before, west))
    tape = prepend([KEEP]*2, west)
    left = ''.join(str(bit(251-width-j)) for j in range(143)) if finite else '0'
    return Row("".join(map(str, tape[:width][::-1])) +
               f"{0x94577+4096*a+2048*b:024b}"[::-1], -width, left, '0')


def replay(program, a, b, turns=1, delay=0, backend="auto", *, toggle=None):
    """A diagnostic toggle changes one generated header after its observation."""
    row = install(program, a, b, turns, delay)
    if toggle is not None and not 0 <= toggle < turns:
        raise ValueError("toggle must name one round")
    t, x = 52, -26
    windows, flip = [], None
    for i in range(turns):
        u, y = t+312+52*delay, x-156-26*delay
        windows.extend([(t, x, 24), (t+26, x-1, 1), (t+52, x-14, 1),
                        (u, y, 41), (u+96, y-29, 24),
                        (u+304, y-133, 33), (u+306, y-135, 33)])
        if toggle == i:
            flip = (u+306, y-123)
        t, x = u+436, y-187
    windows.append((t, x, 24))
    name, data = sample(row, windows, backend, flip=flip)
    bits = iter(int(s[::-1], 2) for s in data)
    history, arms = [f"{a}{b}"], []
    for i in range(turns):
        c = int(program[i % len(program)], 16) >> (2*a+b) & 1
        assert next(bits) == PAIR[2*a+b]
        assert next(bits) == a and next(bits) == b
        assert next(bits) == HIDDEN[2*b+c]
        assert next(bits) == PAIR[2*b+c]
        packet = next(bits)
        for _ in range(2):
            packet ^= (packet >> 1) | (packet >> 2)
        arm = next(bits)
        assert arm == 9 + (packet % (1 << 29) << 4)
        d = arm >> 12 & 1
        assert d == c
        arms.append(d)
        v = c ^ (toggle == i)
        a, b = 1-c, b ^ v
        history.append(f"{a}{b}")
    assert next(bits) == PAIR[2*a+b]
    return name, history, arms
