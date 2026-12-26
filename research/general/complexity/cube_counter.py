"""Physical replays for moving counters, two command tests and a fixed alarm."""

import argparse
from functools import lru_cache
from itertools import product
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.general.complexity.cube import STRIDE, block
from research.general.complexity.packet import inputs, rotate, supply
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ROUND = 4*STRIDE
CLOCK = 30611
TRIPLE = 90956
PERIOD = 256*ROUND


def packet(u, v, e, q, m):
    """Two extra rays in physical order from west to east."""
    if m not in range(4):
        raise ValueError("two register bits required")
    return format(m, "02b")+block(u, v, e, q)[3:]


def amount(u, v, e, q):
    inputs(u, v, e, q)
    g = (u, v, e) == (0, 1, 0)
    h = (u and not v) or (u == v and not e and q)
    return int(g)+2*int(h)


def register(up, q, b):
    """Four lower bits select a signed operation on the next two."""
    if b not in range(4):
        raise ValueError("two register bits required")
    return format(b, "02b")+inputs(up, up, up, 1)+block(0, 1, 0, q)[3:]


def triple(up, q, c):
    return inputs(c)+'00000'+register(up, q, 0)


def right():
    return rotate(supply(), 25)


@lru_cache(maxsize=4)
def prefix(reference, j, t, backend):
    """The fixed reference packet is the only operand of the inverse."""
    row = Row(reference, 0, '0', right())
    engine, pairs = sample(row, [(u, u, 2) for u in range(t)], backend)
    drive = [int(z[::-1], 2) for z in pairs]
    target = ''.join('10'[i % 2] for i in range(j-3*t, j))
    if backend == 'python' or (backend == 'auto' and not INVERSE_EXE.is_file()):
        return restore(t, target, drive)
    data = str(t)+'\n'+''.join(map(str, drive))+'\n'+target+'\n'
    proc = run([INVERSE_EXE, backend], input=data, text=True, capture_output=True, check=True)
    name, strip = proc.stdout.splitlines()
    if (name != engine and backend != 'auto') or len(strip) != 3*t:
        raise ArithmeticError(("inverse", name, len(strip)))
    return strip


def receiver(q, k=0, backend='auto'):
    """Explicit guard for the enabled increment, with initial register three."""
    if k < 0:
        raise ValueError("negative delay")
    t = 30993+ROUND*k
    data = prefix(register(1, 0, 3), -6, t, backend)+register(1, q, 3)
    return Row(data, -4*t-6, '01', right())


def board(up, q, c, k=0, backend='auto'):
    """Explicit row of length 3T+35. Large k entails a large inverse."""
    if k < 0:
        raise ValueError("negative delay")
    t = TRIPLE+PERIOD*k
    data = prefix(triple(1, 1, 0), -1, t, backend)+triple(up, q, c)
    return Row(data, -4*t-1, '10', right())


def selector(up, q, c, r, k=0, backend='auto'):
    """The final guard cell is the fourth input. One is its original value."""
    inputs(up, q, c, r)
    x = board(up, q, c, 2*k, backend)
    if x.data[-36] != '1':
        raise ArithmeticError("unexpected reference guard")
    return Row(x.data[:-36]+inputs(r)+x.data[-35:], x.start, x.left, x.right)


def check_selector(up, q, c, r, backend):
    row = selector(up, q, c, r, backend=backend)
    t = TRIPLE
    a = up & q
    probes = [(j, 0, 92) for j in range(t+3)]
    engine, raw = sample(row, probes, backend)
    first = next((j for j, s in enumerate(raw) if s[0]+s[24]+s[91] == '001'), None)
    expected = t if not a else t+1 if c else t+2 if not r else None
    if first != expected:
        raise ArithmeticError(("three taps", up, q, c, r, first))
    writes = ''.join(s[0] for s in raw[t:])
    if writes != inputs(a, c ^ a, r ^ ((1-q) if up else c)):
        raise ArithmeticError(("selector", up, q, c, r, writes))
    return engine


def check_pair(bits, m, backend):
    data = packet(*bits, m)
    row = Row(data, -2, '0', right())
    engine, raw = sample(row, [(STRIDE, STRIDE-2, 25)], backend)
    expected = packet(*bits, (m+amount(*bits)) % 4)
    if raw != [expected]:
        raise ArithmeticError(("two-ray", bits, m, raw))
    return engine


def check_signed(up, q, b, backend, deep):
    data = register(up, q, b)
    row = Row(data, -6, '0', right())
    probes = [(CLOCK-i, CLOCK+i, 2) for i in reversed(range(4))]
    probes.append((CLOCK, CLOCK-6, 29))
    if deep:
        probes.append((ROUND, ROUND-6, 29))
    engine, raw = sample(row, probes, backend)
    if raw[:4] != ['10', '00', '01', inputs(q, 0)]:
        raise ArithmeticError(("moving clock", up, q, b, raw))
    if deep and raw[-1] != register(up, q, (b+(2*up-1)*q) % 4):
        raise ArithmeticError(("signed operation", up, q, b, raw))
    return engine, raw[4][:6]+raw[4][7:]


def check_receiver(q, backend):
    row = receiver(q, backend=backend)
    t = 30993
    probes = [(i, 0, 5) for i in range(t+1)]+[(t, -100, 101), (t+73, -20, 21)]
    engine, raw = sample(row, probes, backend)
    hits = [i for i, s in enumerate(raw[:t+1]) if s == '00000']
    if hits != ([t] if q else []):
        raise ArithmeticError(("increment alarm", q, hits))
    if not q and raw[-2:] != ['10'*50+'1', '10'*10+'1']:
        raise ArithmeticError(("increment stripe", raw[-2:]))
    return engine


def check_triple(up, q, c, backend, deep):
    row = board(up, q, c, backend=backend)
    t = TRIPLE
    a = up & q
    probes = [(j, 0, 5) for j in range(t+2)]
    probes += [(CLOCK-i, -60334+i, 2) for i in reversed(range(4))]
    probes += [(53228, -37713, 2), (53229, -37714, 2), (53230, -37727, 35), (t-1, 1, 2), (t, -1, 6),
               (t, -100, 101), (t+73, -20, 21)]
    if deep:
        probes.append((ROUND, ROUND-90951, 29))
    probes.sort()
    engine, raw = sample(row, probes, backend)
    values = dict(zip(probes, raw))
    pairs = [values[CLOCK-i, -60334+i, 2] for i in reversed(range(4))]
    if pairs != ['10', '00', '01', inputs(q, 0)] or values[t-1, 1, 2] != inputs(1, 1-a):
        raise ArithmeticError(("two clocks", pairs, values[t-1, 1, 2]))
    if values[t, -1, 6] != inputs(c)+inputs(a)*5 or values[t+1, 0, 5][0] != inputs(c ^ a):
        raise ArithmeticError(("triple", up, q, c))
    first = next((j for j in range(t+2) if values[j, 0, 5] == '00000'), None)
    if first != (t if not a else t+1 if c else None):
        raise ArithmeticError(("first alarm", up, q, c, first))
    if a and not c and (values[t, -100, 101] != '10'*50+'1' or
                        values[t+73, -20, 21] != '10'*10+'1'):
        raise ArithmeticError(("triple stripe", up, q, c))
    if deep and values[ROUND, ROUND-90951, 29] != register(up, q, (2*up-1)*q % 4):
        raise ArithmeticError(("same-orbit arithmetic", up, q, c))
    frame = values[53230, -37727, 35]
    if (frame[12:14] != inputs(q, 1) or values[53228, -37713, 2] != '11' or
            values[53229, -37714, 2] != '00' or (up and frame[0] != inputs(1-c))):
        raise ArithmeticError(("enable", frame))
    return engine, frame[:12]+frame[13:]


def check_short(up, q, c, backend):
    word = list(triple(up, q, c))
    word[2] = '1'
    row = Row(''.join(word), -30671, '0', right())
    engine, raw = sample(row, [(30670, -1, 6), (30671, 0, 1)], backend)
    a = up & q
    if raw != [inputs(1-c)+inputs(a)*3+'00', inputs((1-c) ^ a)]:
        raise ArithmeticError(("short product", up, q, c, raw))
    return engine


def replay(backend='auto', deep=False):
    """Use one uninterrupted run per launch, including any late register read."""
    count = 0
    for up, b in product(range(2), range(4)):
        frames = [check_signed(up, q, b, backend, deep)[1] for q in range(2)]
        if frames[0] != frames[1]:
            raise ArithmeticError(("clean clock", up, b))
        count += 2
    for q in range(2):
        check_receiver(q, backend)
        count += 1
    for up, c in product(range(2), repeat=2):
        frames = []
        for q in range(2):
            check_short(up, q, c, backend)
            engine, frame = check_triple(up, q, c, backend, deep)
            frames.append(frame)
            count += 2
        if up and frames[0] != frames[1]:
            raise ArithmeticError(("clean product input", c))
    for bits in product(range(2), repeat=4):
        check_selector(*bits, backend)
        count += 1
    if deep:
        for bits in product(range(2), repeat=4):
            for m in range(4):
                check_pair(bits, m, backend)
                count += 1
    return engine, count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', choices=['auto', 'avx512', 'avx2', 'python'], default='auto')
    parser.add_argument('--deep', action='store_true')
    args = parser.parse_args()
    print(*replay(args.backend, args.deep))
