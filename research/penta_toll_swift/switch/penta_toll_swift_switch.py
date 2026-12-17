"""Stationary binary increment with a one-cell carry and a fixed overflow alarm."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL
from research.penta.splice.penta_splice import bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, scan
from research.penta_toll.station.penta_toll_station import ADDR, PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import turn


class Run(NamedTuple):
    at_seven: str
    at_five: str
    digits: str
    generated: str
    carry: str
    tail_xor: str
    alarms: tuple


class Branch(NamedTuple):
    digit: int
    ray: int
    west: int
    zero_tick: int
    one_tick: int


def program(word, tail):
    """Only literal input bits select a variable part of the western supply."""
    binary(word)
    if tail < 0:
        raise ValueError("expected a nonnegative number of tail turns")
    tasks = []
    for j, b in enumerate(word+"0"):
        tasks.extend((
            ("last", (4, 4, 3, 3) if b == "0" else (0, 0, 1, 1)),
            ("last", (0, 3, 3, 1)),
            ("burst", (4, 4, 3, 3) if j < len(word) else (0, 2, 0, 2)),
        ))
    return tuple(tasks) + (("burst", (1, 3, 0, 2)),)*tail


@lru_cache(maxsize=4)
def western(word, tail, backend):
    """Finite part of the common western stock needed by these observations."""
    stock = ""
    for mode, mapping in reversed(program(word, tail)):
        stock = turn(stock, mode, mapping, False, backend)
    assert len(stock) == PERIOD*(3*(len(word)+1)+tail)
    return stock


def latch(c):
    if c not in (0, 1):
        raise ValueError("expected one carry bit")
    return bits(PACKETS[3+c], 8)


def install(c, word, tail=2, backend="auto"):
    packet = latch(c)
    west = western(word, tail, backend)
    return Row(west+packet, -len(west))


def replay(c, word, tail=2, *, flip=None, backend="auto", full=True):
    """Simulate once. An optional diagnostic edit follows the site-7 observation."""
    if flip is not None and not 0 <= flip <= len(word):
        raise ValueError("expected a relay index from zero through the input width")
    row = install(c, word, tail, backend)
    count = 3*(len(word)+1)+tail
    changes = None if flip is None else (3*PERIOD*flip, 7)
    points = [(t, SENSOR, 1) for t in range(-row.start+SENSOR+1)] if full else []
    for k in range(count):
        t = PERIOD*k
        points.extend(((t, 0, 8), (t+1, 5, 1), (t+2, 3, 3),
                       (t+ANCHOR, PLATE, len(SPATIAL))))
    points.append((count*PERIOD, 0, 8))
    points.sort()
    assert min(i-t for t, i, _ in points) == row.start
    _, data = sample(row, points, backend, flip=changes)
    column = "".join(v for (_, i, _), v in zip(points, data, strict=True) if i == SENSOR)
    obs = iter(v for (_, i, _), v in zip(points, data, strict=True) if i != SENSOR)
    frames = [tuple(next(obs) for _ in range(4)) for _ in range(count)]
    end = next(obs)
    alarms = tuple(PERIOD*k+ANCHOR for k, (_, _, _, plate) in enumerate(frames)
                   if plate == SPATIAL)
    if full:
        assert scan(column) == alarms
    seven = five = digits = generated = carry = tail_xor = ""
    for j, symbol in enumerate(word+"0"):
        (base, _, first, _), (pair, literal, add, _), (recv, inv, back, _) = frames[3*j:3*j+3]
        incoming = int(base[7])
        assert base == latch(incoming)
        assert incoming == (c if not j else int(carry[-1]))
        q = int(first[2])
        assert q == incoming ^ (j == flip)
        a = int(literal)
        assert literal == symbol
        assert pair == bits(PACKETS[ADDR["low"][2*(1-q)+(1-a)]], 8)
        result, outgoing = int(add[2]), int(add[0])
        assert (result, outgoing) == (q ^ a, q & a)
        assert recv == bits(PACKETS[ADDR["report"][2*(1-outgoing)+result]], 8)
        assert int(recv[4]) == result and int(recv[5]) == 1-outgoing
        assert int(inv) == 1-result and int(back[0]) == outgoing
        seven += base[7]
        five += first[2]
        digits += literal
        generated += add[2]
        carry += add[0]
    high = int(generated[-1])
    for m, (pair, nand, out, _) in enumerate(frames[3*(len(word)+1):]):
        assert pair == bits(PACKETS[ADDR["report"][2*(m % 2)+high]], 8)
        assert (int(nand), int(out[2])) == (1-high*(m % 2), high ^ (m % 2))
        tail_xor += out[2]
    assert end == bits(PACKETS[ADDR["report"][2*(tail % 2)+high]], 8)
    expected = tuple(3*PERIOD*len(word)+2*PERIOD+ANCHOR+2*PERIOD*m
                     for m in range(tail//2+1)) if high else ()
    assert alarms == expected
    if flip is None:
        assert int(generated[::-1], 2) == int(word[::-1] or "0", 2)+c
    return Run(seven, five, digits, generated, carry, tail_xor, alarms)


def branches(row, depth=10):
    """Directly check westbound local gates inside a fixed-width moving cone."""
    if not 2 <= depth <= 17:
        raise ValueError("the small replay checks two through seventeen digits")
    n = min(-row.start, 512)
    if n < 2 or row.start+len(row.data) != 8 or "1" in row.right:
        raise ValueError("expected western stock, an eight-cell packet and a zero tail")
    mask = (1 << (n+8))-1
    start = int(row.data[-8-n:][::-1], 2) & mask
    history = [start]
    for _ in range(1 << (depth+2)):
        x = history[-1]
        history.append(x ^ ((x >> 1) | (x >> 2)))
    positions = [(history[1 << i] ^ start).bit_length()-1 for i in range(depth)]
    if positions[-1] < 2:
        raise ValueError("the last digit is outside the supplied cone")
    assert all(a > b for a, b in zip(positions, positions[1:]))
    contacts = []
    for i, j in enumerate(positions[1:], 1):
        seen = {}
        for t in range(1 << (i+3)):
            left, center, source = (history[t] >> (j-d) & 1 for d in (2, 1, 0))
            if not center:
                assert (history[t+1] >> (j-2) & 1) == (left ^ source)
                seen.setdefault((left, source), t)
                if (left, 1-source) in seen:
                    contacts.append(Branch(i, j-n, left, seen[left, 0], seen[left, 1]))
                    break
        else:
            raise AssertionError("missing branch")
    return tuple(contacts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="input bits, least significant first")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=1)
    parser.add_argument("--tail", type=int, default=2, help="extra stationary turns")
    parser.add_argument("--flip", type=int, help="diagnostic flip of site 7 at this relay")
    parser.add_argument("--depth", type=int, help="also check moving digits on the unedited row")
    parser.add_argument("--quick", action="store_true", help="check spatial matches only at launches")
    args = parser.parse_args()
    print(replay(args.carry, args.word, args.tail, flip=args.flip, full=not args.quick))
    if args.depth:
        for trial in branches(install(args.carry, args.word, args.tail), args.depth):
            print(trial)
