"""Compute from two pending bits, store both new operands, and read both back."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.march_fifo.moving_reel_march_fifo import EMIT, FIRST, FRONT, KEEP, PAIR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WRITE = (0x14e3530, 0x163a, 0x81808e)
HIDDEN = (0x1b24edd284a, 0x1d6b2dd284a, 0x1524edd284a, 0xceb2dd284a)
REPLY = (0x3876e8, 0x3130e8, 0x76e8, 0x130e8)


def prepend(commands, west):
    """Prepend March commands. The nearest western bit is first."""
    for q, h, e in reversed(commands):
        result = bytearray((h >> j) & 1 for j in reversed(range(13)))
        for last in west:
            result.append(q & 1)
            q, e = (q | e) ^ (q >> 1) ^ (last << 25), q
        west = result
    return west


def passes(gate, delay):
    return (FIRST, EMIT[gate], KEEP, KEEP, KEEP, WRITE)+(KEEP,)*(6+2*delay)


def layer(gate, delay, west):
    """The 18-tick ray uses the same boundary for all four stored pairs."""
    data = bytearray((0xe8 >> j) & 1 for j in reversed(range(8)))+prepend([KEEP]*3, west)
    x, edges = HIDDEN[0], []
    for _ in range(18):
        edges.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    for u in reversed(edges):
        b, c = u & 1, u >> 1
        for i, last in enumerate(data):
            b, c = last ^ (b | c), b
            data[i] = b
    return prepend(passes(gate, delay), data)


def plan(program, delays, turns):
    if delays is None:
        delays = [0]*len(program)
    if len(program) != len(delays) or any(d < 0 for d in delays):
        raise ValueError("supply one nonnegative delay per gate")
    ops = [(int(g, 16), d) for g, d in zip(program, delays)]
    if turns is None:
        return ops
    if not ops or turns < 0:
        raise ValueError("a loop needs a program and a nonnegative replay count")
    return [ops[i % len(ops)] for i in range(turns)]


def duration(ops):
    d = sum(wait for _, wait in ops)
    return 52+408*len(ops)+52*d, 26+185*len(ops)+26*d


def install(program, a, b, delays=None, *, turns=None, full=False, east=""):
    """Specify turns to use the infinite loop, otherwise use a finite program."""
    if a not in (0, 1) or b not in (0, 1) or set(east) - {"0", "1"}:
        raise ValueError("expected binary inputs")
    ops = plan(program, delays, turns)
    ticks, shift = duration(ops)
    width = (32 if full else 1)*ticks+shift
    if turns is None:
        phase = 252+39*ticks-shift
        data = bytearray(bit(phase-1-i) for i in range(width))
    else:
        if full:
            raise ValueError("the full fixed exterior is for finite programs")
        body, ops, data = plan(program, delays, None), [], bytearray()
        count = 26
        while count < width:
            op = body[len(ops) % len(body)]
            ops.append(op)
            count += 203+26*op[1]
    for gate, delay in reversed(ops):
        data = layer(gate, delay, data)
    west = prepend([KEEP]*2, data)
    prefix = "".join(str(j) for j in west[:width][::-1])
    left = "".join(str(bit(251-width-j)) for j in range(143))
    return Row(prefix+f"{0x94577+4096*a+2048*b:024b}"[::-1]+east, -width, left, "0")


class Reading(NamedTuple):
    backend: str
    history: tuple[str, ...]
    last_tick: int
    last_origin: int


def replay(program, a, b, backend="auto", *, delays=None, turns=None, full=False, east=""):
    row = install(program, a, b, delays, turns=turns, full=full, east=east)
    ops = plan(program, delays, turns)
    windows = []
    t = x = 0

    def commands(seq):
        nonlocal t, x
        for _ in seq:
            windows.append((t, x-13, 54))
            windows.extend((t+i, x-14, 1) for i in range(26))
            t += 26
            x -= 13

    commands([KEEP]*2)
    for gate, delay in ops:
        commands(passes(gate, delay))
        windows.append((t, x, 41))
        t += 18
        x += 10
        commands([KEEP]*3)
    windows.append((t, x, 24))
    assert (t, -x) == duration(ops)
    name, samples = sample(row, windows, backend)
    values = iter(samples)

    def check(seq):
        records = []
        for q, h, _ in seq:
            raw = int(next(values)[::-1], 2)
            assert raw & 8191 == h
            assert "".join(next(values) for _ in range(26)) == f"{q:026b}"[::-1]
            records.append(raw >> 13)
        return records

    check([KEEP]*2)
    history = [f"{a}{b}"]
    for gate, delay in ops:
        words = check(passes(gate, delay))
        assert words[0] & 0xffffff == PAIR[2*a+b]
        assert words[1] & 0xffffff == FRONT[2*a+b]
        assert (words[1] >> 12) & 1 == a
        assert (words[2] >> 12) & 1 == b
        a, b = b, (gate >> (2*a+b)) & 1
        idx = 2*a+b
        history.append(f"{a}{b}")
        assert words[5] & 0xffffff == PAIR[idx]
        assert words[12:] == [HIDDEN[idx], HIDDEN[3-idx]]*delay
        assert int(next(values)[::-1], 2) == HIDDEN[idx]
        assert check([KEEP]*3)[0] & 0x3fffff == REPLY[idx]
    assert int(next(values)[::-1], 2) == PAIR[2*a+b]
    return Reading(name, tuple(history), t, x)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="truth tables as hex digits, low bit for input 00")
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("--delays", nargs="+", type=int)
    parser.add_argument("--turns", type=int, help="repeat indefinitely and observe these rounds")
    parser.add_argument("--full", action="store_true", help="use the full finite installation")
    args = parser.parse_args()
    print(replay(args.program, *map(int, args.pair), delays=args.delays, turns=args.turns,
                 full=args.full))
