#!/usr/bin/env python3
"""Turn an old count and switch into a fresh counter on one Rule 30 orbit."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass.overview.compass import prepare, program, stock, stock_word
from research.general.traveling_nand.front import tick
from research.general.return_loops.reflect_loop import Compiler


def inverse(target, n, j, phase=0, toggle=0):
    """Use two known histories at rays j and j+1 to prepare the sites below j."""
    mask = (1 << n)-1
    a, b = (sum(stock(k, phase+t) << t for t in range(n)) for k in (j, j+1))
    if toggle:
        a ^= mask
    out = bytearray()
    for z in target:
        v = a | b
        u = z ^ (v.bit_count() & 1)
        out.append(u)
        k = 1
        while k < n:
            v ^= v << k
            k <<= 1
        a, b = ((v << 1) ^ -u) & mask, a
    return out


def arm(target):
    """Keep the two branch payloads and replace the old return controller."""
    c = Compiler(len(target))
    y = int(''.join(map(str, reversed(target))), 2)
    for op in reversed("YXX00X0X10aaa1X0Y1011"):
        if op in "XY":
            y = c.place(y, "0" if op == "X" else "1")
        else:
            y = c.emit(y, 1, int(op == "1"), int(op == "a"))
    y = c.place(c.emit(y, 16, 52437, 13090), "011001010000")
    return bytearray(map(int, format(y, f"0{c.width}b")[::-1][:len(target)]))


def receiver(commands, length):
    """Prepare a common counter receiver for an incoming bit, nearest first."""
    target = program(commands, max(0, length-938))
    bus = bytearray(map(int, '11110000'))
    bus.extend(stock(7-i, 57) for i in range(8, 938))
    bus.extend(inverse(target, 808, -930, 57))
    return arm(bus)[:length]


@lru_cache(maxsize=16)
def control(switch, q, commands, reach=None):
    """Prepare once for all counts, nearest bit first from site -1.

    With a finite reach only the required window is computed. Otherwise
    the returned patch ends where the translated stock can take over.
    """
    if q < 0 or switch not in (0, 1):
        raise ValueError("Expected a nonnegative q and a binary switch")
    start = 2020*q+671
    full = reach is None
    if full:
        reach = 988 + 20620*len(commands.rstrip('0')) + 24*(start+838)
    if reach < 1:
        raise ValueError("Expected a positive reach")
    left = receiver(commands, reach-1)
    out = bytearray([1-switch]) + inverse(left, start, -1, toggle=switch)
    if full:
        while out and out[-1] == stock(44-len(out)):
            out.pop()
    return bytes(out)


def seed(switch, q, count, commands='', reach=None):
    """Return the origin index and integer row before the translation by 44."""
    if count < 9*q+3:
        raise ValueError("The input count must be at least 9q+3")
    prefix = control(switch, q, commands, reach)
    x = int('0'+''.join(map(str, prefix)), 2)
    return len(prefix), x | (prepare('', count, 0)[1] << len(prefix))


def replay(switch, q, count, commands='', rounds=None, flip=False):
    """Follow one trajectory. The optional intervention flips just the output."""
    if rounds is None:
        rounds = len(commands)
    if rounds < 0:
        raise ValueError("Negative round count")
    delay = 2020*q+670
    width, x = seed(switch, q, count, commands, 988+940*(rounds+1))
    for _ in range(delay):
        x = tick(x)
    center = width-1
    high = int(count > 9*q+3)
    assert (x >> center) & 7 == switch + 4*high
    x = tick(x)
    bit = high ^ switch
    assert (x >> center) & 1 == bit
    if flip:
        x ^= 1 << center
        bit ^= 1
    for _ in range(30):
        x = tick(x)
    assert (x >> (width-58)) & ((1 << 20)-1) == 240 + 256*(3671 if bit else 3526)
    for _ in range(808):
        x = tick(x)
    for i in range(rounds+1):
        pos = width-988-940*i
        marker = (x >> pos) ^ stock_word(bit)
        first = (marker & -marker).bit_length()-1
        assert first == (202*bit-2 if bit else 3)
        cmd = 1-((x >> (pos-1)) & 1)
        assert cmd == (int(commands[i]) if i < len(commands) else 0)
        assert (x >> (pos+3)) & 1 == (bit == 0)
        base = delay-149-120*i
        yield delay+839+820*i, base, bit, cmd, base+first
        if i == rounds:
            break
        for _ in range(820):
            x = tick(x)
        bit = int(bit == 0) if cmd else bit+int(bit > 0)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('commands', nargs='?', default='00101')
    parser.add_argument('--switch', type=int, default=1)
    parser.add_argument('--count', type=int, default=3)
    parser.add_argument('--q', type=int, default=0)
    parser.add_argument('--flip', action='store_true')
    args = parser.parse_args()
    print(" tick    base    count    switch    marker")
    for r in replay(args.switch, args.q, args.count, args.commands, flip=args.flip):
        print(''.join(f'{v:8d}' for v in r))
