"""Replay moving product gates and fixed five-cell detectors on the 67-site wave."""

import argparse
from functools import cache
from itertools import product
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.general.complexity.rigid import commands, rotate
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@cache
def supply():
    return dict(commands())[8]


def inputs(*bits):
    if any(bit not in (0, 1) for bit in bits):
        raise ValueError("binary operands required")
    return ''.join(str(int(bit)) for bit in bits)


def launch(u, v, r, f, g, k):
    """Seven rays, including a duplicate of u. The rest of the row is periodic."""
    if k < 0:
        raise ValueError("negative delay")
    delay = 1072 + 2144*k
    s = supply()
    return Row(inputs(g, f, u, v, r, u, 0), -delay, rotate(s, -7)[::-1], s)


def moving(u, v, r, f, g, k, backend):
    row = launch(u, v, r, f, g, k)
    delay = -row.start
    probes = [(t, 6, 7, False) for t in range(delay+1)]
    probes.extend((t, t-delay, 7, True) for t in range(0, delay+1, 536))
    probes.sort()
    engine, raw = sample(row, [p[:3] for p in probes], backend)
    hits = []
    for (t, _, _, gate), window in zip(probes, raw):
        if gate:
            if window != inputs(g, f, u, v, r, u, 0):
                raise ArithmeticError(("moving gate", t, window))
            f, g = f ^ (u & v), g ^ f ^ 1 ^ v ^ r
        elif window == '0010000':
            hits.append(t)
    if hits != [delay]:
        raise ArithmeticError(("first arrival", hits, delay))
    return engine


def block(u, v):
    return '001010011110000' + inputs(u, v, 0, u, 0)


@cache
def prefix(k, backend):
    """One preload per distance, derived from the fixed 11 reference only."""
    if k < 0:
        raise ValueError("negative delay")
    t = 1444 + 68608*k
    reference = Row(block(1, 1), 0, '0', supply())
    engine, pairs = sample(reference, [(j, j, 2) for j in range(t)], backend)
    drive = [int(z[::-1], 2) for z in pairs]
    target = '10'*(3*t//2)
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(t, target, drive)
    data = str(t) + '\n' + ''.join(map(str, drive)) + '\n' + target + '\n'
    proc = run([INVERSE_EXE, backend], input=data, text=True, capture_output=True, check=True)
    name, strip = proc.stdout.splitlines()
    if (name != engine and backend != 'auto') or len(strip) != 3*t:
        raise ArithmeticError(("inverse strip", name, len(strip)))
    return strip


def dock(u, v, k, backend):
    t = 1444 + 68608*k
    row = Row(prefix(k, backend)+block(u, v), -4*t, '01', supply())
    probes = [(j, 0, 5) for j in range(t+1)]
    probes.extend([(t, -137, 137), (t-372, -359, 1), (t-908, -894, 1), (t+73, -28, 29)])
    probes.sort()
    engine, raw = sample(row, probes, backend)
    values = dict(zip(probes, raw))
    hits = [j for j in range(t+1) if values[j, 0, 5] == '00000']
    if hits != ([] if u & v else [t]):
        raise ArithmeticError(("dock", u, v, hits))
    bit = inputs(u & v)
    if values[t-908, -894, 1] != bit or values[t-372, -359, 1] != bit or values[t, 0, 5][0] != bit:
        raise ArithmeticError(("handoff", u, v, t))
    if u & v and (values[t, -137, 137] != '01'*68+'0' or values[t+73, -28, 29] != '10'*14+'1'):
        raise ArithmeticError(("stripe", t))
    return engine


def pair(u, v, k):
    """Sparse launch. No intervening cells have to be materialized."""
    if k < 0:
        raise ValueError("negative delay")
    s = rotate(supply(), 12+9)
    return Row(inputs(u, v), -236-8576*k, s[::-1], rotate(s, 2))


def program(u, v, b, z, k):
    """Add independent literals b,z to the same wave as the sparse pair."""
    if k < 0:
        raise ValueError("negative delay")
    s = rotate(supply(), 12)
    return Row(inputs(b, z)+s[:9]+inputs(u, v), -247-8576*k,
               rotate(s, -2)[::-1], rotate(s, 11))


def execute(u, v, b, z, k, backend):
    """The product is a local argument of the next two physical updates."""
    row = program(u, v, b, z, k)
    t = 245+8576*k
    engine, raw = sample(row, [(t, -2, 4), (t+1, 0, 1), (t+2, 0, 1)], backend)
    expected = [inputs(b ^ (u if z else 1-v), z, u & v, u & v),
                inputs(z ^ (u & v)), inputs(b ^ ((1-v) & ((1-z) | u)))]
    if raw != expected:
        raise ArithmeticError(("product update", k, row.data, raw, expected))
    return engine


def tape(bits, k=0):
    """Explicit expansion of the pair grammar in physical site order."""
    binary(bits)
    if len(bits) % 2 or k < 0:
        raise ValueError("nonnegative position and an even number of bits required")
    s = rotate(supply(), 12)
    data = ''.join(s[:9]+bits[i:i+2]+s[11:]+s*127 for i in range(len(bits)-2, -1, -2))
    return Row(data, 8331-8576*k-len(data), s[::-1], s)


def scan(bits, k, backend):
    row = tape(bits, k)
    m = len(bits)//2
    j = next((i for i in range(m) if bits[2*i:2*i+2] != '11'), None)
    t = 245 + 8576*(k+(max(m-1, 0) if j is None else j))
    engine, raw = sample(row, [(r, 0, 5) for r in range(t+1)], backend)
    hits = [i for i, v in enumerate(raw) if v == '00000']
    if hits != ([] if j is None else [t]) or raw[t] != ('11010' if j is None else '00000'):
        raise ArithmeticError(("pair scan", bits, k, hits, raw[-1]))
    return engine


def replay(backend='auto', deep=False):
    for k in ([0, 1, 3] if deep else [0]):
        for values in product(range(2), repeat=5):
            moving(*values, k, backend)
    for k in ([0, 1] if deep else [0]):
        for u, v in product(range(2), repeat=2):
            dock(u, v, k, backend)
    for k in ([0, 1, 2] if deep else [0]):
        for u, v in product(range(2), repeat=2):
            scan(inputs(u, v), k, backend)
            for b, z in product(range(2), repeat=2):
                execute(u, v, b, z, k, backend)
    for bits in ('', '0011', '110100', '11111001', '111111'):
        engine = scan(bits, 0, backend)
    return engine


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', choices=['auto', 'scalar', 'avx2', 'avx512'], default='auto')
    parser.add_argument('--deep', action='store_true')
    args = parser.parse_args()
    print(replay(args.backend, args.deep), "verified the product path and both stationary alarms")
