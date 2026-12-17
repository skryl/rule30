"""Independent cell sampling for a travelling memory command on Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits import orbits
from research.quick_library.seal.quick_library_seal import field, patch, show, word
from research.quick_library.steer.quick_library_steer import bits


# Rows indexed by current Q, then by distance below the edge.
DELAYS = (
    (8, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 16, 17),
    (9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15),
)
SIGNS = (0x188D, 0x79E)

# Load, write, read, restore, address inversion, read inversion.
SCRIPTS = (
    ((3, 28, 42, 144, 1, 1), (3, 61, 87, 99, 0, 1), (0, 71, 77, 160, 0, 1),
     (4, 27, 49, 59, 1, 0), (0, 23, 37, 87, 1, 0), (8, 66, 78, 93, 0, 1),
     (5, 47, 51, 56, 1, 1), (5, 18, 32, 34, 1, 0), (0, 23, 29, 33, 1, 0),
     (7, 58, 74, 102, 1, 0), (2, 51, 65, 73, 1, 0), (4, 19, 25, 53, 1, 0),
     (5, 19, 25, 104, 1, 1)),
    ((2, 21, 29, 40, 1, 1), (3, 14, 40, 61, 1, 1), (1, 19, 45, 111, 0, 1),
     (10, 83, 87, 90, 1, 1), (4, 53, 65, 76, 1, 0), (8, 23, 71, 74, 1, 0),
     (8, 115, 125, 132, 1, 0), (4, 20, 48, 73, 0, 0), (12, 40, 64, 120, 1, 0),
     (14, 88, 92, 138, 1, 1), (12, 29, 33, 41, 0, 1), (1, 36, 82, 85, 1, 0),
     (3, 20, 26, 51, 0, 1)),
)


def launch(inputs):
    i, j, k = word(inputs, 3)
    return bits(0x203 | i << 2 | j << 3 | k << 8, 10)


def command(inputs, hop):
    """Hop 0 is tick 40. Hop -1 is the computed bit at 32."""
    if hop < -1:
        raise ValueError('first command is at tick 32')
    i, j, k = word(inputs, 3)
    return (1-(i | j)) ^ (hop & 1), k ^ (hop//2 & 1) ^ ((hop & 1) & (i | j))


def position(hop, q, start=5):
    """Tick and physical site of the selected raw command bit."""
    t = 40+8*hop
    return t, start-25-5*hop+(14 if q else 17)


def initial(inputs, ray, raw=None):
    if ray > -60:
        raise ValueError('receiver too close to the command')
    if raw is None:
        return patch(5, launch(inputs))
    word(raw, 3)
    cells = raw[::-1] + ''.join(str(field(i)) for i in range(ray+1, 5))
    return patch(ray-2, cells + launch(inputs))


def watch(inputs, n=0, backend='auto'):
    """Compare columns -9 and 0 through first contact, then observe two commands."""
    if n < 0:
        raise ValueError('nonnegative launch index required')
    row = patch(86+180*n, launch(inputs))
    hit = 135+288*n
    windows = [(s, -9, 10) for s in range(hit+1)]
    windows += [(hit+1, 3, 16), (hit+9, 10, 4)]
    name, values = orbits.sample(row, windows, backend)
    assert [i for i, w in enumerate(values[:-2]) if w[0] != w[-1]] == [hit]
    q, b = command(inputs, 0)
    current, later = values[-2:]
    assert current[:2] == str(q)*2
    assert int(current[12 if q else 15]) == b
    answer = int(later[3 if q else 0])
    assert answer == b ^ (1-q)
    return name, hit, q, b, answer


@dataclass(frozen=True)
class Operation:
    ray: int
    clock: int
    q: int
    b: int
    target: int  # 0 selects A, 1 selects C
    ticks: tuple[int, ...]
    states: tuple[tuple[int, ...], ...]
    gate: tuple[int, ...]


def _read(row, hop, d, inputs, backend, flip=None):
    q, b = command(inputs, hop)
    if flip:
        b ^= 1
    r, t = -60-13*hop-d, 40+8*hop
    load, write, read, close, invert, neg = SCRIPTS[q][d]
    u = DELAYS[q][d]
    assert load <= u < write < read < close <= 160
    ticks = tuple(t+s for s in (load, write, read, close))
    gate = t+u
    windows = [(s, r+s-2, 3) for s in ticks]
    windows += [(s, r+s-1, 2) for s in (gate, gate+1)]
    # Read each intervening command along the very same trajectory.
    for k in range(-1, hop+1):
        a, _ = command(inputs, k)
        s, pos = position(k, a)
        windows.append((s, pos, 1))
    windows.sort()
    name, values = orbits.sample(row, windows, backend, flip=flip)
    raw = dict(zip(windows, values, strict=True))
    for k in range(-1, hop+1):
        a, v = command(inputs, k)
        s, pos = position(k, a)
        assert raw[s, pos, 1] == str(v ^ int(flip is not None and s > flip[0]))
    states = tuple(word(raw[s, r+s-2, 3][::-1], 3) for s in ticks)
    before, written, after, end = states
    target = 1-(b ^ invert)
    assert written[:2] == tuple(v ^ (idx == target) for idx, v in enumerate(before[:2]))
    assert after[2] == written[2] ^ written[target] ^ neg
    assert end[:2] == before[:2]
    a, c = word(raw[gate, gate+r-1, 2][::-1], 2)
    saved = word(raw[gate+1, gate+r, 2][::-1], 2)
    val = b ^ (SIGNS[q] >> d & 1)
    assert saved == ((a ^ val, c ^ a) if q != d%2 else (1-a, c ^ (a | val)))
    return name, Operation(r, t, q, b, target, ticks, states, (a, c, *saved))


def replay(inputs='101', hop=108, d=2, raw=None, diagnostic=False, backend='auto'):
    """Observe one addressed operation, optionally comparing separate single edits."""
    if hop < 108 or not 0 <= d < 13:
        raise ValueError('expected at least 108 hops and a residue from 0 to 12')
    r = -60-13*hop-d
    row = initial(inputs, r, raw)
    name, out = _read(row, hop, d, inputs, backend)
    if diagnostic:
        early = position(-1, command(inputs, -1)[0])
        _, other = _read(row, hop, d, inputs, backend, early)
        assert out.states[0] == other.states[0] and out.gate[:2] == other.gate[:2]
        assert out.target != other.target and out.states[3][:2] == other.states[3][:2]
        _, write, read, close = out.ticks
        for side in (0, 1):
            windows = [(read, read+r-2, 1), (close, close+r-1, 2)]
            _, seen = orbits.sample(row, windows, backend, flip=(write, write+r-side))
            assert int(seen[0]) == out.states[2][2] ^ (side == out.target)
            expected = tuple(v ^ (idx == side) for idx, v in enumerate(out.states[0][:2]))
            assert seen[1] == show(expected)[::-1]
    return name, out


def pair(inputs='101', hop=108, d=2, backend='auto'):
    """Two complementary address choices in one native sampling request."""
    name, a = replay(inputs, hop, d, backend=backend)
    _, b = replay(inputs, hop+2, d, backend=backend)
    assert a.target != b.target and a.q == b.q and a.b != b.b
    checks = []
    for k, op in ((hop, a), (hop+2, b)):
        checks.append((*position(k, op.q), str(op.b)))
        for tick, state in zip(op.ticks, op.states, strict=True):
            checks.append((tick, tick+op.ray-2, show(state)[::-1]))
    checks.sort()
    row = initial(inputs, a.ray)
    windows = [(t, j, len(w)) for t, j, w in checks]
    _, values = orbits.sample(row, windows, backend)
    assert values == [w for _, _, w in checks]
    # Only the short pulse, not the full 321-site signal, is assumed after this edit.
    _, observed = orbits.sample(row, [(*position(hop+2, b.q), 1)], backend,
                                flip=position(hop, a.q))
    assert observed == [str(a.b)]
    return name, a, b


def check(backend='auto'):
    """Cover every steering bit, payload, residue and actual three-bit input."""
    covered = set()
    for i, k, d in product('01', '01', range(13)):
        for state in product('01', repeat=3):
            name, out = replay(i+'0'+k, 108, d, ''.join(state), False, backend)
            covered.add((out.q, out.b, d, out.states[0]))
    assert len(covered) == 416
    for k, state in enumerate(product('01', repeat=3)):
        s = ''.join(state)
        watch(s, k, backend)
        replay(s, 111+k, (5*k) % 13, diagnostic=True, backend=backend)
    return name, len(covered)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='?', default='101', help='literal I,J,K')
    parser.add_argument('--hop', type=int, default=108)
    parser.add_argument('--phase', type=int, default=2, help='distance below the edge, 0 to 12')
    parser.add_argument('--raw', help='optional three initial receiver bits, before the wave')
    parser.add_argument('--diagnostic', action='store_true')
    parser.add_argument('--watch', type=int, metavar='N')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        name, n = check(args.backend)
        print(name, n, 'record operations plus first-contact and intervention tests passed')
    elif args.watch is not None:
        name, t, q, b, answer = watch(args.inputs, args.watch, args.backend)
        print(name, 'first contact', t, 'command', q, 'payload', b, 'answer', answer)
    else:
        name, op = replay(args.inputs, args.hop, args.phase, args.raw, args.diagnostic, args.backend)
        print(name, 'receiver ray', op.ray, 'command', op.q, 'payload', op.b,
              'target', 'AC'[op.target])
        for tick, label, state in zip(op.ticks, ('load', 'write', 'read', 'restore'), op.states):
            print(tick, label, show(state))
        if args.diagnostic:
            print('Three separate single-cell comparisons passed')
