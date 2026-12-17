"""Check the emit and clear tables for the 54-tick Rule 30 mixer."""
from research import REPO_ROOT
from pathlib import Path
from research.quick.lifetime.quick_lifetime_boxes import box, pack
from research.quick.sample.quick_sample import KEYS

PAIRS = {
    'sample': (0x2ffadff5bff09d, 0x10002000e02),
    'emit': (0x2ffadff5e69965, 0x10002106082),
    'clear': (0x2ffadff5bffff0, 0x10002000008)
}


def evolve(x, op, t):
    c, q = PAIRS[op]
    left = c >> t & 1
    assert left or (x & 1) == (q >> t & 1)
    return (2*x+left) ^ (x | (x >> 1))


def follow(x, op, t, b):
    return evolve(x | (b << 16), op, t) & 65535


def trace(op, v):
    result = [KEYS[v]]
    for t in range(54):
        assert all((x % 32 == 16) == (op == 'emit' and v == 0 and t == 17)
                   and (x % 32 == 3) == (op == 'emit' and v == 1 and t == 20)
                   for x in result[-1])
        result.append({follow(x, op, t, b) for x in result[-1] for b in (0, 1)})
    if op != 'sample':
        target = KEYS[1-v if op == 'emit' else 0]
        assert result[-1] <= target
        result[-1] = target
    return result


def link(op, t, source, target):
    words = sorted(target)
    indices = [words.index(follow(x, op, t, b)) for x in sorted(source) for b in (0, 1)]
    assert max(indices) < 128
    return pack(7, indices)


def validate():
    directory = REPO_ROOT / 'Rule30'
    for op in ('emit', 'clear'):
        file = directory / f'QuickMixer{op.title()}.lean'
        lean = file.read_text()
        for v, tag in enumerate(('false', 'true')):
            a = trace(op, v)
            for t, source in enumerate(a[:-1]):
                if t > 0:
                    assert f'| {tag}, {t} => {box(source)}' in lean
                key = link(op, t, source, a[t+1])
                assert f'| {tag}, {t} => {key}' in lean
    for v in (0, 1):
        trace('sample', v)


def period_bits(c, q, period, phase, size):
    for _ in range(size):
        yield (c >> phase) & 1
        c, q = ((c >> 1) | ((c & 1) << (period-1))) ^ (c | q), c


def left_cycle(program, size):
    assert program
    c, q = (sum(PAIRS[o][i] << (54*j) for j, o in enumerate(program)) for i in range(2))
    ticks = len(program)*54
    return list(period_bits(c, q, ticks, ticks-30, size))


def backward(row, c, q):
    z = bytearray(len(row))
    for i, b in enumerate(row):
        z[i] = c
        c, q = b ^ (c | q), c
    return z


def left_finite(program, size):
    diagonal = 16+2574*(len(program)+1)+2145
    full = max(size, diagonal+2145)
    row = bytearray(period_bits(11775, 4096, 15, 11, full))
    background = row[16:16+2145]
    for o in ['clear']+list(reversed(program))+['prelude']:
        c, q = PAIRS['sample' if o == 'prelude' else o]
        for t in reversed(range(24 if o == 'prelude' else 0, 54)):
            row = backward(row, c >> t & 1, q >> t & 1)
    assert row[diagonal:diagonal+2145] == background
    return list(row[:size])


def row(west, a, b, c, high):
    x = 0xfc49aa8 | (a << 6) | (b << 10) | (c << 43) | (high << 167)
    y = 0
    for bit in west:
        y = 2*y + bit
    return (x << len(west)) | y


def roll(y):
    return y ^ ((y >> 1) | (y >> 2))


def test(west, a, b, c, high, program, end, mode):
    y = row(west, a, b, c, high)
    i = len(west)-1
    assert [(y >> (i+j)) & 1 for j in (7, 11, 44)] == [a, b, c]
    v = a
    expect = []
    reports = []
    samples = []
    for t in range(end+1):
        view = (y >> i) & 2047
        if t >= 30:
            k, d = divmod(t-30, 54)
            if k < len(program) or (k == len(program) and d == 0):
                if d == 0:
                    assert (view >> 7) & 1 == (view >> 9) & 1 == v
                if k < len(program):
                    op = program[k]
                    if d == 0 and op == 'emit':
                        expect.append((t+(20 if v else 17), v))
                    if d == 19 and op == 'sample':
                        u = (view >> 10) & 1
                        v = 1-(v | u)
                        samples.append(u)
                    if d == 53:
                        if op == 'clear':
                            v = 0
                        elif op == 'emit':
                            v ^= 1
        tag = (view >> 1) & 31
        if tag in (16, 3):
            reports.append((t, int(tag == 3)))
        if t == 54 and mode == 'watch':
            assert (view >> 7) & 1 == 1-(a | b)
            for v0 in (0, 1):
                copy = y ^ ((((view >> 7) & 1) ^ v0) << (i+7))
                for j in range(193):
                    if j == 30:
                        assert (copy >> (i-j+7)) & 1 == v0
                    if j == 103:
                        assert (copy >> (i-j+10)) & 1 == c
                    if j == 192:
                        assert (copy >> (i-j+7)) & 1 == ((1-v0) | c)
                    copy = roll(copy)
        i -= 1
        y = roll(y)
    assert expect == reports
    if mode == 'watch':
        assert samples[:2] == [b, c]
        flag = a
        pulses = []
        for k, b0 in enumerate(samples):
            flag |= b0
            if flag:
                pulses.append(101+108*k)
        assert pulses == [t for t, bit in reports if not bit]
    return len(reports), samples.count(0), samples.count(1)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--loops', type=int, default=16)
    parser.add_argument('--suffix', type=lambda s: int(s, 0), default=0x123)
    args = parser.parse_args()
    assert args.loops >= 2 and args.suffix >= 0
    validate()
    print('All register and detector routes passed.')
    cyclic = ['sample', 'emit']
    mixed = ['emit', 'sample', 'clear', 'sample', 'emit', 'sample', 'emit']
    for mode, cycle in [('watch', cyclic), ('mixed', mixed), ('finite', mixed)]:
        program = cycle*(args.loops if mode != 'finite' else 1)
        end = 30+54*len(program)+(256 if mode == 'finite' else 0)
        west = (left_finite if mode == 'finite' else left_cycle)(cycle, end+8)
        total = [0, 0, 0]
        for index in range(8):
            ans = test(west, index & 1, index >> 1 & 1, index >> 2 & 1,
                       args.suffix, program, end, mode)
            total = [a+b for a, b in zip(total, ans)]
        print(mode, 8*len(program), 'commands,', total[0], 'reports,',
              total[1], 'zero samples,', total[2], 'one samples')


if __name__ == '__main__':
    main()
