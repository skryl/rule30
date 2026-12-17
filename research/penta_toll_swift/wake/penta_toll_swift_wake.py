"""Two arithmetic outputs rejoin in a growing Rule 30 counter."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL
from research.penta_toll.overview.penta_toll import ANCHOR, PLATE, SENSOR, scan
from research.penta_toll_swift.bounce.penta_toll_swift_boot_down import REFLECT
from research.penta_toll_swift.bounce.penta_toll_swift_boot_packet import header
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD, turn
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import supply
from research.penta_toll_swift.sync.penta_toll_swift_boot_sync import PROBES, alignments


TOGGLE = (4, 4, 0, 0)
MARKS = (12, 16)
ADDRESSES = (15, 13, 12, 10, 9, 7, 4, 3)


class Circuit(NamedTuple):
    nand: int
    xor: int
    returned: tuple
    guard: int
    nor: int


class Carry(NamedTuple):
    source: int
    target: int
    delay: int
    control_site: int
    inverted: bool


class Trial(NamedTuple):
    gates: Circuit
    packets: tuple
    raw_register: str
    moving: tuple
    starts: tuple
    alarms: tuple


def packet(q, b):
    if q not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    return header(q, b) + "".join(str(int(i in MARKS)) for i in range(8, 17))


@lru_cache(maxsize=4)
def western(turns, backend):
    """The first command is NAND. All later commands complement the register."""
    if turns < 1:
        raise ValueError("expected at least one turn")
    future = supply(turns - 1, backend, TOGGLE)
    return turn(future, "burst", REFLECT, True, backend)


def raw_gate(row, backend="auto"):
    """These five windows need no western cells."""
    points = [(1, 5, 1), (2, 5, 1), (248, 251, 3), (249, 252, 1), (505, 508, 1)]
    _, (a, c, block, f, g) = sample(row, points, backend)
    assert f == g
    return Circuit(int(a), int(c), (int(block[1]), int(block[0])), int(block[2]), int(f))


def circuit(q, b, backend="auto"):
    """The site-252 output recurs every 256 ticks one cell per tick farther east."""
    result = raw_gate(Row(packet(q, b)), backend)
    assert result == Circuit(1 - q * b, q ^ b, (1 - q * b, q ^ b), 1 - q, 1 - (q | b))
    return result


def controls(q, b, depth=8, *, backend="auto"):
    """Locate actual one-tick gates by comparing moving digit phases.

    A negative moving address needs the true western prefix. We include
    the first 512 such addresses for deeper tests and fail if insufficient.
    No selected observation is ever fed back into the simulation.
    """
    if not 2 <= depth <= 20:
        raise ValueError("the finite replay supports 2 through 20 digits")
    left = "" if depth <= 8 else western(1, backend)[-512:]
    value = int((left + packet(q, b))[::-1], 2)
    states = [value]
    for _ in range(1 << depth):
        value ^= (value >> 1) | (value >> 2)
        states.append(value)
    rays = tuple((states[1 << i] ^ states[0]).bit_length() - 1 for i in range(depth))
    if rays[-1] < 0:
        raise ValueError("the last digit lies beyond the supplied western prefix")
    assert all(a > c for a, c in zip(rays, rays[1:]))
    addresses = tuple(j - len(left) for j in rays)
    assert addresses[:8] == ADDRESSES[:depth]
    visits = []
    for i, (a, c) in enumerate(zip(rays, rays[1:])):
        half = 1 << i
        guard = lambda t: bool((states[t] >> (c + 1)) & 3)
        first = next(t for t in range(half) if guard(t) != guard(t + half))
        on = first if guard(first) else first + half
        pin = c + 1 if states[on] >> (c + 1) & 1 else c + 2
        inverted = guard(first) != bool(states[first] >> a & 1)
        pairs = set()
        for t in range(first, 1 << depth, half):
            digit = states[t] >> a & 1
            old = states[t] >> c & 1
            pairs.add((digit, old))
            assert guard(t) == (states[t] >> pin & 1) == (digit ^ inverted)
            assert states[t + 1] >> c & 1 == old ^ guard(t)
        assert len(pairs) == 4
        visits.append(Carry(a - len(left), c - len(left), first, pin - len(left), inverted))
    return addresses, tuple(visits)


def replay(q, b, turns=3, *, backend="auto"):
    """Check every possible alarm start through the penultimate turn boundary."""
    side = packet(q, b)
    left = western(turns, backend)
    row = Row(left + side, -len(left))
    end = PERIOD * (turns - 1)
    clock_stop = end + max(d for d, _ in PROBES) - WARMUP
    points = [(t, -5590, 1) for t in range(clock_stop + 1)]
    points.extend((j * PERIOD, 0, 8) for j in range(turns + 1))
    points.extend((j * PERIOD + 2, 3, 1) for j in range(turns))
    points.extend((j * PERIOD, j * PERIOD + 4, 12) for j in range(turns + 1))
    points.append((1, 5, 1))
    points.sort()
    assert min(i - t for t, i, _ in points) == row.start
    _, values = sample(row, points, backend)
    column = "".join(v for (_, i, _), v in zip(points, values, strict=True) if i == -5590)
    raw = {key: v for key, v in zip(points, values, strict=True) if key[1] != -5590}
    # The older clock function includes a 344-tick launch. The dummy prefix
    # lies before all forty clock probes and never enters a comparison.
    hits = alignments("0" * WARMUP + column)
    starts = tuple(PERIOD * j for j in range(turns))
    assert hits == sum(1 << t for t in starts)
    packets = tuple(raw[j * PERIOD, 0, 8] for j in range(turns + 1))
    fixed = "".join(p[5] for p in packets)
    moving = tuple(raw[t, t + 4, 12] for t in (*starts, turns * PERIOD))
    first = raw[1, 5, 1]
    assert fixed[1] == moving[1][1] == first == str(1 - q * b)
    assert all(p == header(int(p[5]), int(p[4])) for p in packets)
    assert all(fixed[j + 1] == raw[t + 2, 3, 1] != fixed[j]
               for j, t in enumerate(starts) if j)
    assert all(int(moving[j][-1]) == t % 2 for j, t in enumerate(starts))
    alarms = tuple(t for j, t in enumerate(starts) if fixed[j + 1] != moving[j][-1])
    assert alarms == (starts if first == "1" else ())
    return Trial(raw_gate(row, backend), packets, fixed, moving, starts, alarms)


class Counter(NamedTuple):
    pairs: tuple
    sends: tuple
    carries: str
    values: tuple
    reports: tuple


@lru_cache(maxsize=4)
def closed_west(turns, mode, backend):
    if mode not in (3, 4) or turns < 1:
        raise ValueError("expected modulus 3 or 4 and at least one turn")
    targets = (2, 3, 3, 0) if mode == 3 else (1, 3, 2, 0)
    y = ""
    for _ in range(turns):
        y = turn(y, "burst", targets, False, backend)
    return y


def closed(q, b, turns=4, mode=3, *, backend="auto"):
    """Read every physical operand, emission and carry and scan all complete alarms."""
    side = packet(q, b)
    left = closed_west(turns, mode, backend)
    row = Row(left + side, -len(left))
    points = [(t, SENSOR, 1) for t in range(turns * PERIOD + SENSOR + 1)]
    starts = tuple(j * PERIOD for j in range(turns))
    for t in starts:
        points.extend(((t, 0, 8), (t+1, 2, 4), (t+2, 3, 3),
                       (t+4, 3, 1), (t+ANCHOR, PLATE, len(SPATIAL))))
    points.append((turns * PERIOD, 0, 8))
    points.sort()
    assert min(i - t for t, i, _ in points) == row.start
    _, data = sample(row, points, backend)
    column = "".join(v for (_, i, _), v in zip(points, data, strict=True) if i == SENSOR)
    raw = {key: v for key, v in zip(points, data, strict=True) if key[1] != SENSOR}
    reports = scan(column)
    assert reports == tuple(t + ANCHOR for t in starts
                             if raw[t + ANCHOR, PLATE, len(SPATIAL)] == SPATIAL)
    pairs = tuple(raw[t, 0, 8][4:6][::-1] for t in (*starts, turns * PERIOD))
    sends = []
    carries = ""
    for j, t in enumerate(starts):
        a, c = map(int, pairs[j])
        assert raw[t, 0, 8] == header(a, c)
        carry, nand = raw[t+1, 2, 4][::3]
        inv, xor = raw[t+2, 3, 3][::2]
        assert (carry, nand, inv, xor) == tuple(map(str, (a*c, 1-a*c, 1-a, a ^ c)))
        sent = nand + xor if mode == 3 else xor + inv
        sends.append(sent)
        carries += carry
        assert pairs[j+1] == sent[::-1]
        if mode == 3:
            assert (carry == "1") == (pairs[j+1] == "00")
            assert (t + ANCHOR in reports) == (raw[t+4, 3, 1] == "1") == (pairs[j] == "00")
    value = lambda p: int(p[0]) + (mode - 2) * int(p[1])
    values = tuple(map(value, pairs))
    assert values == tuple((value(pairs[0]) + k) % mode for k in range(turns + 1))
    return Counter(pairs, tuple(sends), carries, values, reports)


class Stream(NamedTuple):
    emitted: str
    input_carry: str
    returned: str
    inverted: str
    next_carry: str
    lag_exponent: int


def transmitter(word, *, backend="auto"):
    """Run the first arithmetic station of the long channel on the exact finite seed."""
    binary(word)
    if not word:
        return Stream("", "", "", "", "", 7)
    west = ""
    for digit in reversed(word[1:] + "0"):
        take = (1, 1, 0, 0) if digit == "0" else (3, 3, 2, 2)
        west = turn(west, "burst", take, False, backend)
        west = turn(west, "burst", (1, 3, 3, 0), False, backend)
    row = Row(west + header(1, int(word[0])), -len(west))
    assert len(west) == 2*PERIOD*len(word)
    points = []
    for k in range(2*len(word)):
        t = PERIOD*k
        points.extend(((t, 0, 8), (t+1, 2, 4), (t+2, 3, 3)))
    _, data = sample(row, points, backend)
    emitted = incoming = returned = inverted = carried = ""
    for j, digit in enumerate(word):
        a, f, g, z, u, v = data[6*j:6*j+6]
        q, b = int(a[5]), int(a[4])
        assert a == header(q, b) and a[4] == digit
        assert a[5] == (carried[-1] if j else "1")
        assert (f[0], f[3], g[2]) == (str(q*b), str(1-q*b), str(q ^ b))
        assert z == header(int(f[3]), int(g[2]))
        assert (u[3], v[2], v[0]) == (str(1-(q ^ b)), str(1-(q | b)), f[0])
        emitted += g[2]
        incoming += a[5]
        returned += z[4]
        inverted += u[3]
        carried += v[0]
    assert int(emitted[::-1], 2) + (int(carried[-1]) << len(word)) == int(word[::-1], 2)+1
    return Stream(emitted, incoming, returned, inverted, carried, len(west)+7)


class Train(NamedTuple):
    delay: int
    positions: tuple
    headers: tuple
    payloads: tuple


def compact(q, b, word, hops=2):
    """Advance every tick. The packed cone omits only rays west of the finite seed."""
    binary(word)
    if hops < 1 or q not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits and a positive number of hops")
    n = len(word)
    delay = 1 << (n + 7)
    x = int((word[::-1] + header(q, b))[::-1], 2)
    messages = []
    for tick in range(1, hops*delay+n+6):
        # Bit i in x is the physical site tick-n+i after the update.
        x ^= (x >> 1) | (x >> 2)
        local = tick % delay
        if local == 1:
            messages.append("")
        if 1 <= local <= n+5:
            messages[-1] += str((x >> (n+5-local)) & 1)
    packets = tuple(v[:5] for v in messages)
    words = tuple(v[5:] for v in messages)
    positions = tuple(delay*m+5 for m in range(hops+1))
    assert packets[0][:2] == f"{1-q*b}{q ^ b}"
    assert len(messages) == hops+1 and len(set(messages)) == 1
    return Train(delay, positions, packets, words)


class Windows(NamedTuple):
    pairs: tuple
    adjacent: tuple
    stream_lengths: tuple
    digit_offsets: tuple


def windows(q, b, count, *, backend="auto"):
    """Every tick from 1 through the end of the last quadratic window is read."""
    if count < 1:
        raise ValueError("expected at least one window")
    side = packet(q, b)
    widths = tuple(64*(4*m+3) for m in range(count))
    size = widths[-1]
    west = closed_west((size + PERIOD - 1) // PERIOD, 3, backend)[-size:]
    x = start = int((west + side)[::-1], 2)
    pairs, adjacent, frames, rays = [], [], [], []
    tick = 0
    for width in widths:
        block = []
        for i in range(width):
            x ^= (x >> 1) | (x >> 2)
            tick += 1
            if not tick & (tick-1) and x != start:
                rays.append((start ^ x).bit_length()-1-size)
            block.append((x >> (size+4-i)) & 1)
            if i == 1:
                adjacent.append(((x >> (size+4)) & 1) + 2*block[1])
        pairs.append(block[0] + 2*block[1])
        frames.append(block)
    assert tuple(rays[:8]) == ADDRESSES
    assert pairs[0] == (1-q*b) + 2*(q ^ b)
    assert all(y == (x + (1 if q ^ b else 3)) % 4 for x, y in zip(pairs, pairs[1:]))
    assert all(y == (x + 1) % 4 for x, y in zip(adjacent, adjacent[1:]))
    offsets = tuple(4-j for j in rays[6:] if 4-j < widths[0])
    for m, block in enumerate(frames):
        for i, j in enumerate(offsets):
            if m+(1 << i) < count:
                later = frames[m+(1 << i)]
                assert block[:j] == later[:j] and block[j] != later[j]
    for n in range(1, min(len(offsets), count.bit_length()-1)+1):
        assert len({tuple(v[j] for j in offsets[:n]) for v in frames[:1 << n]}) == 1 << n
    return Windows(tuple(pairs), tuple(adjacent), widths, offsets)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=0, help="also check the stationary receiver")
    parser.add_argument("--depth", type=int, default=8, help="number of moving digits")
    parser.add_argument("--closed", type=int, choices=(3, 4), help="run the closed counter")
    parser.add_argument("--compact", help="send literal bits west of the packet")
    parser.add_argument("--hops", type=int, default=2)
    parser.add_argument("--word", help="increment this least-significant-bit-first word")
    parser.add_argument("--windows", type=int, help="read successive stationary windows")
    options = parser.parse_args()
    if options.word is not None:
        print(transmitter(options.word))
        raise SystemExit(0)
    for a, b in product(range(2), repeat=2):
        if options.compact is not None:
            print(a, b, compact(a, b, options.compact, options.hops))
            continue
        if options.windows is not None:
            print(a, b, windows(a, b, options.windows))
            continue
        if options.closed:
            print(a, b, closed(a, b, options.turns or 4, options.closed), flush=True)
            continue
        print(a, b, circuit(a, b))
        addresses, gates = controls(a, b, options.depth)
        print("digit rays", addresses)
        print("first active gate dates", tuple(g.delay for g in gates))
        if options.turns:
            print(replay(a, b, options.turns), flush=True)
