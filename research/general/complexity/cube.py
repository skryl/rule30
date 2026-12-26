"""A stationary five-cell alarm and a live three-control bit flip."""

import argparse
from itertools import product

from research.general.complexity.packet import inputs, rotate, supply
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


STRIDE = 137216
BASE = 0x48E87E
MASKS = (0xAC50, 0x8212A0, 0x2250100, 0xB)
WIDTH = 26

# First offset at which the result differs from its initial value by the
# table f, indexed by f in little-endian truth-table order.
DELAY = (
    0, 200, 250, 106, 387, 417, 544, 36, 202, 98, 317, 304, 594, 1127, 732, 466, 442, 659,
    194, 34, 60, 131, 807, 238, 209, 713, 64, 46, 79, 253, 468, 100, 126, 77, 53, 268, 49,
    163, 51, 119, 55, 291, 108, 1250, 68, 260, 170, 208, 43, 13, 256, 2, 786, 19, 559, 123,
    62, 279, 224, 632, 617, 8, 66, 87, 477, 314, 90, 96, 168, 538, 440, 44, 57, 289, 5,
    1174, 948, 652, 10, 137, 438, 232, 455, 92, 3, 191, 572, 139, 29, 230, 236, 31, 27, 271,
    183, 58, 130, 574, 675, 240, 174, 518, 697, 606, 112, 204, 38, 114, 402, 178, 658, 421,
    714, 180, 961, 464, 295, 382, 386, 157, 297, 196, 368, 529, 23, 11, 81, 83, 82, 32, 20,
    22, 73, 91, 296, 247, 158, 4, 14, 354, 583, 223, 229, 821, 841, 331, 341, 419, 365, 115,
    548, 113, 674, 571, 805, 175, 463, 156, 179, 129, 128, 214, 124, 26, 93, 121, 30, 439,
    140, 389, 266, 216, 262, 233, 181, 258, 275, 37, 288, 401, 17, 39, 6, 199, 95, 441, 643,
    169, 45, 285, 220, 89, 86, 7, 9, 712, 444, 65, 695, 143, 624, 393, 18, 16, 227, 151,
    737, 190, 164, 54, 434, 67, 176, 195, 379, 71, 48, 52, 120, 50, 160, 125, 259, 282, 400,
    101, 47, 59, 269, 63, 12, 28, 432, 406, 359, 72, 35, 340, 1, 235, 109, 80, 1502, 152,
    41, 117, 201, 203, 333, 467, 103, 911, 25, 318, 76, 480,
)


def block(u, v, e, q):
    """Each initial cell is a constant, one variable, or its complement."""
    inputs(u, v, e, q)
    a = BASE
    for bit, mask in zip((u, v, e, q), MASKS):
        a ^= bit*mask
    return format(a, "026b")[::-1]


def board(u, v, e, q, k=0):
    """The outer periods match for every address, including the idle row."""
    if k < 0:
        raise ValueError("negative packet index")
    return Row(block(u, v, e, q), -75-STRIDE*k,
               rotate(supply(), -1)[::-1], rotate(supply(), 25))


def tape(ops, k=0):
    """Put each operation farther west, filling all gaps with the same wave."""
    if k < 0:
        raise ValueError("negative packet index")
    start = -75-STRIDE*k
    stock = rotate(supply(), -1)
    rows = [block(*op) for op in ops]
    if not rows:
        return Row('', start, stock[::-1], stock)
    gap = (stock*(STRIDE//67))[WIDTH:]
    return Row(gap.join(reversed(rows)), start-(len(rows)-1)*STRIDE,
               stock[::-1], rotate(stock, WIDTH))


def diagnostic(observed, stage, target, backend):
    """Independent truth-table query on a fresh finite cone, outside the launch."""
    changed = observed[:7]+str(int(observed[7]) ^ 1)+observed[8:]
    engine, result = sample(Row(changed), [(stage, stage, 1)], backend)
    if result != [inputs(1-target)]:
        raise ArithmeticError(("diagnostic", engine, observed, stage, result, target))


def check(row, u, v, e, q, k, backend, diagnostics=True, repeat=False):
    """All execution data and alarms are from a single untouched orbit."""
    t = 65+STRIDE*k
    p = v & e
    a = u & p
    probes = [(j, 0, 5) for j in range(t+11)]
    probes += [(t-2, -2, 1), (t-1, -8, 27), (t, -7, 25), (t+1, 1, 1),
               (t+2, 2, 1), (t+12, 5, 1)]
    schedule = [(t+12+j+r, 5+j+r, 1)
                for r in ((0, STRIDE) if repeat else (0,)) for j in DELAY]
    probes.extend(schedule)
    pins = [(t+12+j+r, 5+j+r, 23)
            for r in ((0, STRIDE) if repeat else (0,)) for j in (306, 322, 440, 490, 734)]
    probes.extend(pins)
    if a:
        probes.extend((t-65+j, -66-j, 2) for j in range(4))
        probes.append((t-62, -72, 152))
    probes.sort()
    engine, windows = sample(row, probes, backend)
    values = dict(zip(probes, windows))
    negated = values[t-1, -8, 27]
    contact = values[t, -7, 25]
    actual = (values[t-2, -2, 1] + negated[7] + contact[7:12] + contact[12] +
              contact[16] + values[t+1, 1, 1] + values[t+2, 2, 1] + values[t+12, 5, 1])
    expected = inputs(p, 1-a, a, 0, 0, 0, 0, u, p, a, a, q ^ a)
    if actual != expected:
        raise ArithmeticError(("product and target", engine, actual, expected))
    hit = next((j for j in range(t+11) if values[j, 0, 5] == '00000'), None)
    first = t if not a else (None if q else t+10)
    if hit != first:
        raise ArithmeticError(("first alarm", engine, hit, first))
    for i, slot in enumerate(schedule):
        f = i % 256
        difference = (f >> (4*u+2*v+e)) & 1
        if values[slot] != inputs(q ^ a ^ difference):
            raise ArithmeticError(("controlled operation", engine, slot, f, values[slot]))
    address = 4*u+2*v+e
    r = q ^ ((0x9F >> address) & 1)
    s = q ^ ((0xC6 >> address) & 1)
    states = (r, r ^ u, s, s ^ v, s ^ v ^ (u & v))
    for i, slot in enumerate(pins):
        x = values[slot]
        if x[0]+x[12]+x[20]+x[22] != inputs(states[i % 5], u, v, e):
            raise ArithmeticError(("register", engine, slot, x))
    if negated[9:11] != '11' or contact[7:9] != inputs(a, 0):
        raise ArithmeticError(("product transition", engine, negated, contact))
    if a:
        pairs = [values[t-65+j, -66-j, 2] for j in range(4)]
        if pairs != ['11', '00', '01', inputs(1-q, 0)]:
            raise ArithmeticError(("clock", engine, pairs))
        if diagnostics and not q:
            window = values[t-62, -72, 152]
            alternate = Row(window[:3]+'0'+window[4:], -72)
            _, raw = sample(alternate, [(72, 0, 1), (74, 5, 1)], backend)
            if raw != ['1', '0']:
                raise ArithmeticError(("clock sensitivity", engine, raw))
    if diagnostics:
        diagnostic(negated, 13, q ^ a, backend)
        diagnostic(contact, 12, q ^ a, backend)
    return engine


def replay(backend='auto', deep=False):
    count = 0
    for k in (0, 1) if deep else (0,):
        for bits in product(range(2), repeat=4):
            engine = check(board(*bits, k), *bits, k, backend, repeat=deep and not k)
            count += 1
    cases = [(1, 1, 1, 0), (0, 1, 0, 1)]
    if deep:
        cases.insert(0, (1, 1, 1, 1))
    check(tape(cases), 1, 1, 1, 0, int(deep), backend)
    return engine, count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', choices=['auto', 'avx512', 'avx2', 'python'], default='auto')
    parser.add_argument('--deep', action='store_true')
    args = parser.parse_args()
    print(*replay(args.backend, args.deep))
