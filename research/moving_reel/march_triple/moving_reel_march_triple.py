"""Keep three literal inputs, then transfer a controlled XOR to the Duo queue."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.march_cache.moving_reel_march_cache import KEEP, field
from research.moving_reel.march_duo.moving_reel_march_duo import HIDDEN, REPLY, layer, passes, prepend
from research.moving_reel.march_fifo.moving_reel_march_fifo import FRONT, PAIR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Each record is indexed by a+2*b+4*c.
RECORD = (0x12f524edd284a, 0xdfd6b2dd284a, 0x1bb24edd284a, 0x31eceb2dd284a,
          0x151b24edd284a, 0x1deceb2dd284a, 0x2d1b24edd284a, 0x344ceb2dd284a)


def ports(a, b, c):
    return a, a ^ b ^ c, b if a else c


def action(a, s, q):
    return 1-a, 1 ^ q ^ (s & a), s ^ a ^ q ^ (a & q)


def release(west):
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
    return data


def install(a, b, c, waits, delay=None, *, full=False, east=""):
    """Observe a KEEP loop, or release after waits pairs into one Duo XOR round."""
    if {a, b, c} - {0, 1} or set(east) - {"0", "1"}:
        raise ValueError("use binary inputs")
    if waits < 0 or (delay is not None and delay < 0) or (full and delay is None):
        raise ValueError("use nonnegative delays and full only for a finite schedule")
    n = 5+2*waits
    if delay is None:
        width = 39*n+64
        data = field([KEEP], width, loop=True)
    else:
        ticks = 634+52*(waits+delay)
        shift = 279+26*(waits+delay)
        width = (32 if full else 1)*ticks+shift
        phase = 252+39*ticks-shift
        terminal = bytearray(bit(phase-1-i) for i in range(width))
        data = prepend([KEEP]*n, release(layer(6, delay, terminal)))
    prefix = "".join(str(j) for j in data[:width][::-1])
    left = "".join(str(bit(251-width-j)) for j in range(143))
    raw = 0xdfe92dd284a | (a << 26) | (b << 29) | (c << 32)
    return Row(prefix+f"{raw:050b}"[::-1]+east, -width, left, "0")


class Reading(NamedTuple):
    backend: str
    samples: tuple[str, ...]
    released: str | None
    returned: str | None
    last_tick: int
    last_origin: int


def replay(a, b, c, waits, delay=None, backend="auto", *, full=False, east=""):
    row = install(a, b, c, waits, delay, full=full, east=east)
    a, b, c = map(int, (a, b, c))
    checks = []
    reads = []
    t = x = 0

    def issue(command):
        nonlocal t, x
        q, h, _ = command
        checks.append((t, x-13, 13, h))
        checks.extend((t+s, x-14, 1, q >> s & 1) for s in range(26))
        t += 26
        x -= 13

    for _ in range(5):
        issue(KEEP)
    u, v = a, c
    for i in range(2*waits+1):
        checks.append((t, x, 50, RECORD[u+2*b+4*v]))
        triple = ports(u, b, v)
        if reads:
            assert triple == action(*reads[-1])
        reads.append(triple)
        checks.extend((t+10, x+j, 1, k) for j, k in zip((23, 41, 42), triple))
        if i < 2*waits:
            issue(KEEP)
            u, v = 1-u, v ^ b

    first = result = None
    if delay is not None:
        y = int(not (b or c))
        first = f"{a ^ y}{a}"
        result = f"{a}{y}"
        idx = 2*(a ^ y)+a
        t += 18
        x += 10
        checks.append((t, x, 22, REPLY[idx]))
        for _ in range(3):
            issue(KEEP)
        for i, cmd in enumerate(passes(6, delay)):
            if i < 2:
                checks.append((t, x, 24, (FRONT if i else PAIR)[idx]))
            elif i == 2:
                checks.append((t, x+12, 1, a))
            elif i == 5:
                checks.append((t, x, 24, PAIR[2*a+y]))
            elif i >= 12:
                checks.append((t, x, 41, HIDDEN[(2*a+y) ^ (3*(i % 2))]))
            issue(cmd)
        checks.append((t, x, 41, HIDDEN[2*a+y]))
        t += 18
        x += 10
        checks.append((t, x, 22, REPLY[2*a+y]))
        for _ in range(3):
            issue(KEEP)
        checks.append((t, x, 24, PAIR[2*a+y]))
    else:
        t += 10
    checks.sort()
    name, values = sample(row, [(tick, j, w) for tick, j, w, _ in checks], backend)
    for value, (tick, j, w, expected) in zip(values, checks):
        assert int(value[::-1], 2) == expected, (tick, j, w, expected)
    return Reading(name, tuple("".join(map(str, q)) for q in reads), first, result, t, x)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("triple", help="three binary digits a,b,c")
    parser.add_argument("waits", type=int, help="number of two-pass holding cycles")
    parser.add_argument("--release", type=int, help="also release into Duo with this delay")
    parser.add_argument("--full", action="store_true", help="use the full finite installation")
    args = parser.parse_args()
    if len(args.triple) != 3:
        parser.error("supply three input bits")
    print(replay(*map(int, args.triple), args.waits, args.release, full=args.full))
