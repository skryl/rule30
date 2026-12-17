"""Persistent phase tests and an autonomous receiver for delayed messages."""

from collections.abc import Sequence
from dataclasses import dataclass
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sense.transit_sense import advance, source


# Digits specify sites -1 and 0, least significant bit first.
GATES = (
    "32132200131203", "32122312210323", "23311131201130", "22211102011300",
    "32132231103230", "32122330232113", "33323322210323", "22201113320113",
    "22210231210323", "33323333201130", "00231100232113", "32123311020113",
    "22211022103230", "23300022120113", "32122303201130", "32132213320113",
)
PUT = ("13", "01")
FINISH = ("1222011", "1333232", "0012220", "0122201")
WALL = 0xC5B27E
Script = tuple[tuple[int, int], ...]
Query = tuple[int, int, int, int]


def wall(t: int, lo: int, count: int) -> bytearray:
    x = WALL
    mask = (1 << 28) - 1
    for _ in range(t % 4):
        x = ((x << 2 | x >> 26) ^ (x << 1 | x >> 27 | x)) & mask
    return bytearray(x >> (i % 28) & 1 for i in range(lo, lo+count))


def pulses(w: Script, start: int) -> str:
    return "".join(PUT[a] + GATES[g] for a, g in w) + FINISH[(start+7) % 4]


def operate(x: int, commands: str) -> int:
    for c in commands:
        y = x*4 + int(c)
        x = (y ^ (y >> 1 | y >> 2)) & 32767
    return x


def compute(w: Script, value: int) -> int:
    for a, g in w:
        value = (g >> (a + 2*value)) & 1
    return value


def inverse(y: bytearray, a: int, b: int) -> bytearray:
    """Knowing the top two input cells, solve the lower ones in descending order."""
    x = bytearray(len(y))
    x[-2:] = bytes((a, b))
    for i in range(len(y)-1, 1, -1):
        a, b = y[i] ^ (a | b), a
        x[i-2] = a
    return x


def program(t: int, commands: str, width: int) -> bytearray:
    if width < 2:
        raise ValueError("need room for the command pair")
    y = wall(t+len(commands), 1-width, width)
    for q in reversed(commands):
        y = inverse(y, int(q) & 1, int(q) >> 1)
    return y


def visible(x: int) -> tuple[int, bool]:
    return x & 1, bool(x & 3)


def first(x: int, y: int, limit: int) -> tuple[int, int, int]:
    for t in range(limit):
        if visible(x) != visible(y):
            far = int((x ^ y) & 1 == 0)
            return t, far, (x >> far) & 1
        x, y = advance(x, 1), advance(y, 1)
    raise ValueError("identical visible traces through the limit")


def bits(x: int, width: int) -> str:
    return format(x, f"0{width}b")[::-1]


def digits(x: bytearray) -> str:
    return x.translate(bytes.maketrans(b"\x00\x01", b"01")).decode()


@dataclass(frozen=True)
class Probe:
    start: int
    far: int
    address: int
    time: int
    target: int
    prefix: str
    commands: str
    script: Script | None


def compile_probe(x: int, y: int, limit: int, w: Script | None = None) -> Probe:
    """Without a script, read at the common return. Otherwise execute the gates."""
    t, far, invert = first(x, y, limit)
    if w is None:
        target = 1
        commands = str(invert) + "0"*(limit-t-1)
    else:
        target = 15
        w = ((invert, 6),) + w
        commands = pulses(w, t)
    time = t+len(commands)
    # Extra guard interval for the independent sample of the untouched left tail.
    left = 28*(t+time+2)
    goal = program(t, commands, left+1)
    if target == far:
        goal.pop()  # The first pulse needs a low center, supplied by the source.
    else:
        goal.extend([0]*(target-1-far))
    history = []
    for _ in range(t):
        history.append((x & 1, x >> 1 & 1))
        x = advance(x, 1)
    for a, b in reversed(history):
        goal = inverse(goal, a, b)[:-2]
    address = target-2*t-far
    if goal[:56] != wall(0, -left, 56) or len(goal) != left+address:
        raise RuntimeError("receiver failed to settle on the fixed tail")
    return Probe(t, far, address, time, target, digits(goal), commands, w)


def check(seed: str, queries: Sequence[Query], backend: str) -> str:
    """Each query asks for one ordinary cone in right-moving coordinates."""
    queries = sorted(queries)
    if backend == "python":
        def samples():
            x, last = int(seed[::-1], 2), 0
            for t, pos, width, _ in queries:
                x = advance(x, t-last)
                last = t
                yield x >> pos & ((1 << width) - 1)
        name = backend
        values = list(samples())
    else:
        reqs = "".join(f"{t} {pos} {width}\n" for t, pos, width, _ in queries)
        result = run([ROOT / "orbit_fast", backend], input=seed+"\n"+reqs,
                     text=True, capture_output=True, check=True)
        name, *rows = result.stdout.splitlines()
        values = [int(r[::-1], 2) for r in rows]
    for q, actual in zip(queries, values, strict=True):
        if q[-1] != actual:
            raise RuntimeError(f"sample {q} gave {actual}")
    return name


def replay(p: Probe, x: int, label: int, backend: str = "auto", hold: int = 32) -> str:
    end = p.time + 4*hold
    origin = len(p.prefix) - p.address
    pad = max(0, 2*end + 4 - origin)
    head = digits(wall(0, -origin-pad, pad)) + p.prefix
    origin += pad
    size = max(2, x.bit_length())
    seed = head + bits(x, size) + "0"*(2*end+16)
    qs = []

    def sample(t: int, j: int, width: int, expected: int):
        qs.append((t, origin+j-2*t, width, expected))

    for t in {0, p.start, p.time, end}:
        qs.append((t, len(head), size, advance(x, t)))
    for i, q in enumerate(p.commands):
        sample(p.start+i, -1, 2, int(q))
    if p.script is not None:
        b = label ^ p.script[0][0]
        for i, (a, g) in enumerate(p.script):
            t = p.start+16*i
            sample(t, 1, 15, b << 14)
            sample(t+2, 1, 15, (1 if a else 4) + (b << 14))
            b = compute(((a, g),), b)
            sample(t+16, 1, 15, b << 14)
        sample(p.time, 1, 14, int(digits(wall(p.time, 1, 14))[::-1], 2))
        label = b
    for t in range(p.time, end+1, 4):
        sample(t, p.target, 1, label)
    return check(seed, qs, backend)


def chamber(w: Script, horizon: int) -> str:
    """A finite receiver before an arbitrary blank gap, including its marker."""
    if not 16*len(w) <= horizon or horizon < 8:
        raise ValueError("horizon must include the input gate")
    code = program(0, pulses(w, 0), 2*horizon-14)
    return digits(code) + "0"*13 + "1"


def period(device: str, limit: int = 1 << 18) -> int:
    x = seed = int(device[::-1], 2)
    for t in range(1, limit+1):
        x = advance(x, 1)
        if x == seed:
            return t
    raise ValueError("receiver period exceeds search limit")


def delayed(w: Script, d: int, b: int, backend: str = "auto", suffix: str = "101011",
            horizon: int | None = None) -> str:
    """The program is unchanged when the location, payload or suffix changes."""
    h = 16*len(w) if horizon is None else horizon
    device = chamber(w, h)
    marker = len(device)-1
    seed = device + "0"*(2*d-2) + str(1-b) + str(b) + suffix + "0"*(2*h+2)
    qs = [(t, marker, 1, 1) for t in range(d)]
    qs.append((d, 0, marker, int(device[:-1][::-1], 2)))
    qs.append((d, marker, 2, 2*b))
    for i in range(len(w)+1):
        t = 16*i
        qs.append((d+t, marker+1-2*t, 1, compute(w[:i], b)))
    for t in range(16*len(w)+7, h+1, 4):
        qs.append((d+t, marker+1-2*t, 1, compute(w, b)))
    return check(seed, qs, backend)


def demo(backend: str = "auto"):
    level, i, j = 9, 256, 769
    src = source(level)
    x, y = src.phases[i], src.phases[j]
    match = ((x ^ y) & -(x ^ y)).bit_length()-1
    for script in (None, ((1, 7), (1, 6), (0, 14))):
        p = compile_probe(x, y, len(src.phases), script)
        for label, data in enumerate((x, y)):
            name = replay(p, data, label, backend)
        print(f"{name}  phases {i}/{j}, same {match} cells, split at {p.start}, "
              f"output ray {p.target} from tick {p.time}")
    w = ((1, 7),)
    device = chamber(w, 16)
    spacing = period(device)
    for delay in (spacing, 2*spacing, 3*spacing):
        for b in (0, 1):
            name = delayed(w, delay, b, backend)
        print(f"{name}  {len(device)}-cell NAND receiver, first arrival {delay}, "
              f"both outputs verified at tick {delay+16}")


if __name__ == "__main__":
    demo()
