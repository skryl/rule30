"""Add one program bit to two generated bits, wait, and return a new pair."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.march_duo.moving_reel_march_duo import HIDDEN, KEEP, PAIR, plan, prepend
from research.moving_reel.march_triple.moving_reel_march_triple import RECORD, ports
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def output(op, x, y):
    if op < 2:
        return op ^ (x & y), op
    if op == 2:
        return x, x ^ y
    return 1 ^ x ^ y, x


def scan(ticks, count, low, base, west):
    data = bytearray((low >> j) & 1 for j in reversed(range(count)))+west
    edges = []
    for _ in range(ticks):
        edges.append(base & 3)
        base ^= (base >> 1) | (base >> 2)
    for v in reversed(edges):
        b, c = v & 1, v >> 1
        for i, last in enumerate(data):
            b, c = last ^ (b | c), b
            data[i] = b
    return data


def push(a):
    return 7, 31, (0x3f9e84a if a else 0x16c284a), PAIR[0]


def pull(op):
    if op < 2:
        return 18, 8, 0xe8, HIDDEN[0]
    if op == 2:
        return 24, 12, 0x85b, RECORD[6]
    return 24, 15, 0x6820, RECORD[7]


def layer(op, delay, west):
    data = scan(*pull(op), prepend([KEEP]*(3 if op < 2 else 4), west))
    data = scan(*push(op % 2), prepend([KEEP]*(4+2*delay), data))
    return prepend([KEEP]*2, data)


def duration(ops):
    ticks = 52+sum((259 if op < 2 else 291)+52*d for op, d in ops)
    shift = 26+sum((131, 131, 142, 145)[op]+26*d for op, d in ops)
    return ticks, shift


def install(program, x, y, delays=None, *, turns=None, full=False, east=""):
    if set(program) - set("0123") or {x, y} - {0, 1} or set(east) - {"0", "1"}:
        raise ValueError("use operations 0..3 and binary inputs")
    ops = plan(program, delays, turns)
    ticks, shift = duration(ops)
    width = (32 if full else 1)*ticks+shift
    if turns is None:
        phase = 252+39*ticks-shift
        data = bytearray(bit(phase-1-i) for i in range(width))
    else:
        if full:
            raise ValueError("full patch available for finite programs only")
        data = bytearray()
        body, ops = plan(program, delays, None), []
        size = 26
        while size < width:
            op, d = body[len(ops) % len(body)]
            ops.append((op, d))
            size += (156, 156, 173, 176)[op]+26*d
    for op, d in reversed(ops):
        data = layer(op, d, data)
    west = prepend([KEEP]*2, data)
    prefix = "".join(str(j) for j in west[:width][::-1])
    left = "".join(str(bit(251-width-j)) for j in range(143))
    return Row(prefix+f"{0x94577+4096*x+2048*y:024b}"[::-1]+east, -width, left, "0")


class Reading(NamedTuple):
    backend: str
    history: tuple[str, ...]
    triples: tuple[str, ...]
    last_tick: int
    last_origin: int


def replay(program, x, y, backend="auto", *, delays=None, turns=None, full=False, east=""):
    row = install(program, x, y, delays, turns=turns, full=full, east=east)
    ops = plan(program, delays, turns)
    x, y = int(x), int(y)
    checks, triples, history = [], [], [f"{x}{y}"]
    t = j = 0

    def issue(n):
        nonlocal t, j
        q, h, _ = KEEP
        for _ in range(n):
            checks.append((t, j-13, 13, h))
            checks.extend((t+s, j-14, 1, q >> s & 1) for s in range(26))
            t += 26
            j -= 13

    def ray(steps, count, value, base):
        nonlocal t, j
        for s in range(steps):
            checks.append((t+s, j+s, 1, base & 1))
            base ^= (base >> 1) | (base >> 2)
        t += steps
        j += steps-count
        checks.append((t, j, count, value))

    issue(2)
    for op, d in ops:
        a = op % 2
        checks.append((t, j, 24, PAIR[2*x+y]))
        issue(2)
        ray(*push(a))
        issue(4)
        u, v, w = a, 1-y, 1-x
        triples.append(f"{u}{v}{w}")
        for i in range(2*d+1):
            checks.append((t, j, 50, RECORD[u+2*v+4*w]))
            checks.extend((t+10, j+k, 1, b) for k, b in zip((23, 41, 42), ports(u, v, w)))
            if i < 2*d:
                issue(1)
                u, w = 1-u, w ^ v
        ray(*pull(op))
        issue(3 if op < 2 else 4)
        x, y = output(op, x, y)
        history.append(f"{x}{y}")
    checks.append((t, j, 24, PAIR[2*x+y]))
    assert (t, -j) == duration(ops)
    checks.sort()
    name, samples = sample(row, [(tick, pos, w) for tick, pos, w, _ in checks], backend)
    for record, (tick, pos, w, expected) in zip(samples, checks):
        assert int(record[::-1], 2) == expected, (tick, pos, w, expected)
    return Reading(name, tuple(history), tuple(triples), t, j)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="0 AND, 1 NAND, 2 controlled XOR, 3 XNOR and swap")
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("--delays", nargs="+", type=int)
    parser.add_argument("--turns", type=int)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.program, *map(int, args.pair), delays=args.delays, turns=args.turns,
                 full=args.full))
