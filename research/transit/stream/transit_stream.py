"""Replay delayed physical pair writes and the four-tick receiver stream."""

from collections.abc import Sequence

from research.transit.instruction.transit_instruction import orbit, physical

PERIOD = 123
GROUND = 0x3E3AF4404F2A5DFDA6AD99230B14370


def action(data: int, command: int, s: int = 2) -> int:
    """Pair encodings use physical order, first cell the high bit."""
    b, d = (data >> 1) ^ (s & 1), (data & 1) ^ (s & 1)
    return ((b ^ (d & bool(command))) << 1) | (d ^ (command >> 1))


def pair(x: int, i: int) -> int:
    return ((x >> i & 1) << 1) | (x >> (i+1) & 1)


def advance(x: int, ticks: int) -> int:
    """Cells numbered from left to right, in the frame moving right."""
    for _ in range(ticks):
        x ^= x >> 1 | x >> 2
    return x


def feed(z: int, bit: int) -> int:
    """Invert the four-tick cone. Here the low bit is the rightmost cell."""
    x = z
    for _ in range(4):
        x = (x >> 2) ^ (x >> 1 | x)
    return (z >> 1) | ((x & 1) ^ bit) << 7


def periodic(length: int) -> int:
    count = (length+PERIOD-1)//PERIOD
    return GROUND*((1 << (count*PERIOD))-1)//((1 << PERIOD)-1) & ((1 << length)-1)


def prepend(data: int, tape: int, width: int) -> int:
    if not 0 <= data < 4:
        raise ValueError("expected a two-bit record")
    z = 32+64*data
    result = 0
    for i in range(width):
        result |= (z >> 1 & 1) << i
        z = feed(z, tape >> i & 1)
    return result


def compile_tape(records: Sequence[int]) -> int:
    """The changed prefix. Its length bound is 123*len(records)."""
    width, bits = 0, 0
    for data in reversed(records):
        bits = prepend(data, bits | GROUND << width, width+PERIOD)
        width += PERIOD
    return bits


def seed(records: Sequence[int], command: int, left: int, right: int) -> str:
    width = PERIOD*len(records)
    if not 0 <= command < 4 or left < width or right < 2:
        raise ValueError("invalid command or insufficient seed length")
    bits = compile_tape(records) | periodic(left-width) << width
    return f"{bits:0{left}b}{command:02b}" + "0"*(right-2)


def states(records: Sequence[int], command: int, steps: int) -> list[int]:
    result = [command]
    for i in range(steps):
        data = records[i] if i < len(records) else 3
        command = action(data, command)
        result.append(command)
    return result


def stream(records: Sequence[int], command: int, extra: int, backend: str) -> str:
    steps = len(records)+extra
    left = PERIOD*(len(records)+1)+7*steps
    start = seed(records, command, left, 2+8*steps)
    name, rows = physical(start, range(0, 4*steps+1, 4), left+2, backend)
    for k, (x, c) in enumerate(zip(rows, states(records, command, steps), strict=True)):
        j = left-7*k
        if pair(x, j) != c:
            raise RuntimeError(f"command mismatch at instruction {k}")
        suffix = records[k:]
        width = PERIOD*len(suffix)
        part = compile_tape(suffix) | periodic(j-width) << width
        if f"{x & ((1 << j)-1):0{j}b}"[::-1] != f"{part:0{j}b}":
            raise RuntimeError(f"remaining tape mismatch at instruction {k}")
    return name


def deep(n: int = 12, visits: int = 3, backend: str = "auto") -> str:
    rays, _ = orbit(n)
    width = 3-rays[-1]
    events = []
    for i, d in enumerate(rays):
        if d > -3:
            continue
        for k in range(visits):
            events.append(((2*k+1) << i, d, (-d-1)//2))
    if not events:
        raise ValueError("need at least one distant visit")
    times = sorted({t+r for t, _, s in events for r in (0, s+2)})
    initial = "0"*(width-1)+"1"+"0"*(2*times[-1])
    name, samples = physical(initial, times, width, backend)
    rows = dict(zip(times, samples, strict=True))
    for t, d, s in events:
        j = width-1+d-2
        p = j+2*(s+2)-1
        x, y = rows[t], rows[t+s+2]
        if not (x >> (j+2) & ((1 << (2*s+1))-1)) == 1:
            raise RuntimeError(f"missing aperture at {d} on tick {t}")
        cmd, data = pair(x, p), pair(x, j)
        if not cmd or pair(y, j) != action(data, cmd, s):
            raise RuntimeError(f"bad write at {d} on tick {t}")
    return name


if __name__ == "__main__":
    records = (1, 3, 1, 3, 1, 3, 1, 0)
    for c in range(4):
        result = " ".join(f"{x:02b}" for x in states(records, c, len(records)+5))
        print(result)
        name = stream(records, c, 40, "auto")
    print(f"Program, continuation and all remaining tape cells match on {name}")
    print(f"Deep writes on one orbit match on {deep()}")
