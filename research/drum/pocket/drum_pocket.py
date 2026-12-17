"""Two delayed bit deliveries with quiet blocks on the Drum lane."""

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.thread_pair.moving_reel_thread_pair import WEST, HEAD, EAST, SLOTS, TURN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

COMMANDS = {
    "E": (WEST, HEAD, EAST),
    "H": (0x766cf5fe77, 0x3da65, 0x182000180),
    "S": (0x767ce777f7, 0x2678, 0x102100008),
}


def schedule(u, v, w, blocks):
    """Emit two bits at u, u+1 and again at independently chosen v, w."""
    if not 0 <= u < u+1 < v < w < blocks:
        raise ValueError("require nonnegative u and u+1 < v < w < blocks")
    return "".join("E" if k in (u, u+1, v, w) else "H" for k in range(blocks))


def install(program, a, b, *, full=False):
    """The short form keeps just the part needed for this replay."""
    if set(program)-set(COMMANDS) or a not in (0, 1) or b not in (0, 1):
        raise ValueError("use E, H or S commands and two input bits")
    n = len(program)
    ticks, shift = 78+39*n, 37+18*n
    width = shift-1+(32 if full else 1)*ticks
    phase = 252+39*ticks-shift
    tail = bytearray(bit(phase-1-i) for i in range(width))
    for cmd in reversed("EE"+program):
        q, h, e = COMMANDS[cmd]
        tape = bytearray(h >> i & 1 for i in reversed(range(18)))
        for last in tail:
            tape.append(q & 1)
            q, e = (q | e) ^ (q >> 1) ^ (last << 38), q
        tail = tape[:width]
    left = "".join(str(bit(250-width-j)) for j in range(143))
    data = "".join(map(str, tail[::-1]))+f"{0x1d12+64*a+4*b:013b}"[::-1]
    return Row(data, -1-width, left, "0")


def replay(program, a, b, backend="auto", *, edits=(), full=False):
    """Check the actual register, west trace, early pin and two late pins."""
    row = install(program, a, b, full=full)
    edits = set(edits)
    if any(not 0 <= i < len(program) or program[i] != "E" for i in edits):
        raise ValueError("flip only on emission blocks")
    flips = [(103+39*i, -44-18*i) for i in sorted(edits)]
    checks, pins = [], []
    for i, cmd in enumerate("EE"+program):
        q, h, _ = COMMANDS[cmd]
        checks.append((39*i, -18*i-19, 18, h))
        checks.extend((39*i+t, -18*i-20, 1, q >> t & 1) for t in range(39))
    state = a+2*b
    for k in range(len(program)+1):
        t, x = 78+39*k, -36-18*k
        assert (1 if state == 4 else state) == a+2*b
        checks.append((t, x-1, *SLOTS[state]))
        if k == len(program):
            break
        cmd = program[k]
        v = a if cmd == "E" else 0
        pins.append(str(v))
        checks.extend([(t+17, x-8, 1, v), (t+24, x-7, 1, 1-v), (t+25, x-8, 1, v)])
        if cmd == "H":
            if state == 1:
                state = 4
        else:
            state = TURN[state][int(k in edits)]
            a, b = b, a ^ (k in edits)
    checks.sort()
    name, values = sample(row, [item[:3] for item in checks], backend, flips=flips)
    for value, (t, x, size, expected) in zip(values, checks, strict=True):
        assert int(value[::-1], 2) == expected, (t, x, size, expected, value)
    return name, "".join(pins), (a, b)


if __name__ == "__main__":
    program = schedule(4, 19, 22, 30)
    print(program)
    for edits in ((), (4,), (5,), (4, 5)):
        print(edits, replay(program, 1, 1, edits=edits))
