"""A generated second-generation contact and a common western strip."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE, crossing, tick, verify_safe


PROGRAM = Program(("1", ""))
SEED = 0xEDF3E
CARRIER = 0x65716A7A3
SPAN = 36864
LENGTH = 3545


def digits(z, n):
    return f"{z:0{n}b}"[::-1]


def layout(m=0, n=0):
    if m < 0 or n < 0:
        raise ValueError("negative parameter")
    period = 18+SPAN*533*m
    t = LENGTH*period
    b = 41*(t+13+n)
    q = b+13-t
    return period, t, b, q, q+2*t, t+24+129*(t+13+n)


def hop(z):
    return z ^ ((z >> 1) | (z >> 2))


@lru_cache(None)
def trace(word=SEED):
    """The first 21 moving bits with 36 repeating carrier bits."""
    east = CARRIER >> 21 | (CARRIER & (2**21-1)) << 15
    z = word | east << 21
    rows = []
    for _ in range(SPAN):
        rows.append(z & (2**21-1))
        nxt = hop(z | (z >> 21 & 3) << 57)
        z = nxt & (2**57-1)
    if z != word | east << 21:
        raise AssertionError("incomplete high-ray period")
    return tuple(rows)


def commands(m=0, n=0):
    period, t, _, q, _, _ = layout(m, n)
    y = trace()
    for k, (_, tape) in enumerate(PROGRAM.states("10", 4)):
        if not tape:
            break
        now = period*(launch(3*k, tape)-launch(0, "10"))
        j = 3*k+1
        pin = (y[(period << j) % SPAN] ^ SEED).bit_length()-1
        value = y[now % SPAN] >> pin & 1
        if value != int(tape[0]):
            raise AssertionError("wrong head")
        yield tape, now, j, q+pin+now, value
    if (trace(0xCDF3E)[t % SPAN] & 1 or
            trace(0x9911)[3136*period % SPAN] & 1):
        raise AssertionError("edited parent or head did not change the child")


def check_gate(z):
    """Both choices of the next unknown bit at each step."""
    possible = {z}
    for t in range(25):
        if t % 13 == 0 and all(x % 2048 in SAFE for x in possible):
            return "lock", t
        if t % 13 == 11 and all(x % 65536 == PACKET for x in possible):
            return "packet", t
        c = CLOCK >> (t % 13) & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("unqualified hit")
        possible = {tick(x | b << 24, c) % 2**24 for b in (0, 1) for x in possible}
    raise AssertionError("no conclusion")


@lru_cache(None)
def western():
    """The twelve inverse cells needed for the entrance light cone."""
    z = 0x800
    y = trace()
    for t in reversed(range(layout()[1])):
        prev = y[t % SPAN] & 3
        for i in reversed(range(12)):
            prev = (prev << 1) | ((z >> i & 1) ^ int(bool(prev & 3)))
        z = prev & 4095
    return digits(z, 12)


def cone(b):
    """Relative to q, retain exactly the needed lower continuation."""
    t = layout()[1]
    ring = digits(CARRIER, 36)
    tail = (ring*((2*t+35)//36))[21:2*t]
    return Row(western()+digits(SEED, 21)+tail+str(b), -12, "0", ring[1:]+ring[:1])


def ordinary(b=1, edit=None, backend="auto"):
    """Replay a literal cone at the smallest period through contact."""
    _, t, _, q, _, _ = layout()
    contacts = [(u, i-q, 1) for _, u, _, i, _ in commands()]
    changes = {None: None, "head": (0, 17), "parent": (7362, 7362+7),
               "late": (t-4, t+3)}
    if edit not in changes or b not in (0, 1):
        raise ValueError("invalid trial")
    _, rows = sample(cone(b), contacts+[(t, t-12, 24)], backend, flip=changes[edit])
    return "".join(rows[:-1]), int(rows[-1][::-1], 2)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, default=0)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--ordinary", action="store_true")
    args = parser.parse_args()
    print("P, T, station, ray, input and first alarm", layout(args.scale, args.extra))
    for row in commands(args.scale, args.extra):
        print(row)
    verify_safe()
    assert len(list(crossing())) == 130
    for z in (0xA23800, 0xA3E800, 0xA22800, 0xA8C800):
        print(hex(z), check_gate(z))
    if args.ordinary:
        for b, edit in ((1, None), (0, None), (1, "head"), (1, "parent"), (1, "late")):
            heads, field = ordinary(b, edit)
            print("Minimum-period cone", b, edit, heads, hex(field))
