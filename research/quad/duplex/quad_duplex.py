"""Two writes to one pair of Rule 30 rays, followed by a Boolean command.

Each instruction is a hexadecimal truth table and a single data bit.
The bit index for f(d,q) is 2*d+q. The independent orbit runner samples
actual cells. Optional interventions are separate from ordinary replays.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Outgoing polarity, E, M(0), M(1), P(0), P(1), bridge.
TABLES = (
    (0, 0, 8306, 111730, 113123, 13333, 79336),
    (0, 0, 15502, 109198, 106923, 8619, 68320),
    (0, 0, 15626, 109386, 106497, 8193, 258869),
    (0, 1, 32030, 128286, 118261, 25589, 261769),
    (0, 1, 21150, 122270, 123771, 21883, 72329),
    (1, 0, 378, 103050, 99107, 7160, 177337),
    (0, 0, 8318, 111742, 113129, 13337, 113129),
    (0, 0, 5498, 99706, 105401, 3001, 177970),
    (0, 0, 11614, 114014, 110849, 15550, 86341),
    (0, 0, 8302, 111726, 113145, 13316, 224534),
    (0, 0, 378, 103050, 99107, 7160, 177970),
    (1, 1, 21150, 122270, 123771, 21883, 72040),
    (0, 0, 13594, 108314, 109263, 10959, 213739),
    (0, 0, 15662, 109422, 106544, 8240, 72329),
    (1, 0, 15502, 109198, 106923, 8619, 67667),
    (0, 0, 2850, 105698, 102199, 5943, 170146),
)
BASE = 8318, 8894
WIDTH = 18
PERIOD = 2779
IDLE = 6, 0


def parse(program: str):
    if (not isinstance(program, str) or len(program) % 2 or
            set(program[::2].lower()) - set('0123456789abcdef') or
            set(program[1::2]) - set('01')):
        raise ValueError('an instruction is a hex truth table followed by 0 or 1')
    return [(int(f, 16), int(d)) for f, d in zip(program[::2], program[1::2])]


def evaluate(f: int, d: int, q: int):
    return (f >> (2*d+q)) & 1


@lru_cache(maxsize=131072)
def _drive(high: int) -> int:
    """The low bit after eleven updates with a zero just below this window."""
    x = high << 1
    for _ in range(11):
        x ^= x >> 1 | x >> 2
    return x & 1


@lru_cache(maxsize=1)
def stock() -> str:
    """Derive the supply in order from ray -1 downwards."""
    p = TABLES[6][4]
    high = p | 14 << WIDTH
    s = [f'{p:018b}']
    for _ in range(WIDTH, 3*PERIOD):
        b = _drive(high) ^ (high >> 17 & 1)
        high = (high << 1 | b) & ((1 << 22)-1)
        s.append(str(b))
    data = ''.join(s)
    if data[PERIOD:2*PERIOD] != data[2*PERIOD:]:
        raise AssertionError('unexpected left period')
    return data[:2*PERIOD]


def _pull(word: int, rim: int, target: str) -> str:
    """Solve a triangular eleven-tick preimage from higher rays down."""
    high = word | rim << WIDTH
    answer = [f'{word:018b}']
    for y in target:
        b = _drive(high) ^ int(y)
        high = (high << 1 | b) & ((1 << 22)-1)
        answer.append(str(b))
    return ''.join(answer)


@lru_cache(maxsize=32)
def _lower(program: str) -> str:
    fixed = stock()
    data = fixed[:PERIOD]
    for f, d in reversed(parse(program)):
        _, _, m0, _, p0, p1, bridge = TABLES[f]
        target = data + fixed[PERIOD:2*PERIOD-36]
        data = _pull((p0, p1)[d], 14, _pull(bridge, m0 & 15, target))
    return data


def initial(q: int, program: str) -> Row:
    if q not in (0, 1):
        raise ValueError('initial command must be a bit')
    data = _lower(program)
    upper = f'{BASE[0]:018b}'[::-1] + str(int(q)) + '1'
    return Row(data[::-1] + upper, -len(data), stock()[PERIOD:], '0')


def replay(q: int, program: str, count: int, backend='auto', *, flip=None):
    """Sample successive launches. A diagnostic flip is (stage, kind).

    The three supported kinds are store at +2, control at +2 and rewrite
    at +13. Sampling at that same tick precedes a requested intervention.
    """
    if count < 1:
        raise ValueError('a positive number of launches is required')
    row = initial(q, program)
    ops = parse(program)
    change, event, kind = None, -1, ''
    if flip is not None:
        event, kind = flip
        choices = {'store': (2, -2), 'control': (2, 14), 'rewrite': (13, -4)}
        if not 0 <= event < count or kind not in choices:
            raise ValueError('flip a store, control or rewrite at a sampled launch')
        phase, offset = choices[kind]
        t = 22*event + phase
        change = (t, t-36*event+offset)
    windows = []
    for k in range(count):
        for phase, offset, width in ((0, -18, 38), (2, -4, 19), (11, -36, 38),
                                     (13, -4, 3), (22, -36, 20), (33, -36, 1)):
            t = 22*k + phase
            windows.append((t, t-36*k+offset, width, k, phase))
    windows.sort()
    engine, raw = sample(row, [w[:3] for w in windows], backend, flip=change)
    lines = {(w[3], w[4]): s for w, s in zip(windows, raw)}
    records = []
    bias = 0
    for k in range(count):
        f, d = ops[k] if k < len(ops) else IDLE
        out_bias, e, m0, m1, p0, p1, bridge = TABLES[f]
        start = lines[k, 0]
        assert int(start[:18][::-1], 2) == (p0, p1)[d]
        assert int(start[18:36][::-1], 2) == BASE[bias]
        assert start[36:] == f'{q ^ bias}1'
        assert (int(start[16]), int(start[14])) == (1-d, e)
        write = lines[k, 2]
        assert (int(write[2]), int(write[0]), int(write[18])) == (d, e, q ^ bias)
        stored = int(write[2]) ^ int(event == k and kind == 'store')
        command = q ^ int(event == k and kind == 'control')
        middle = lines[k, 11]
        assert int(middle[:18][::-1], 2) == bridge
        assert int(middle[18:36][::-1], 2) == (m0, m1)[stored]
        assert middle[36:] == f'{command}1'
        assert (int(middle[34]), int(middle[32])) == (stored, e)
        second = lines[k, 13]
        d2, e2 = int(second[2]), int(second[0])
        assert (d2, e2) == (stored ^ (1-command), e ^ command)
        e2 ^= int(event == k and kind == 'rewrite')
        result = evaluate(f, stored, e2 ^ e)
        final = lines[k, 22]
        assert int(final[:18][::-1], 2) == BASE[out_bias]
        assert final[18:] == f'{result ^ out_bias}1'
        # An edit to the next command can occur before its launch at +33.
        assert int(lines[k, 33]) == result ^ int(event == k+1 and kind == 'control')
        records.append((k, 22*k, f, stored, command, d2, e2, result))
        q, bias = result, out_bias
    return engine, records


def return_check(backend='auto'):
    """Verify one early return of the first record and an active distant one.

    This optional long replay uses a fixed fixture. The two launch phases
    are twelve ticks apart. The general archive epochs are much later.
    """
    row = initial(0, '116081')
    tick = 1 << 20
    stage = tick // 22

    def windows(t, j):
        return [(t+i, t+i+j-40, 60) for i in (0, 2, 11, 13, 22, 33, 35)]

    first = windows(0, 0)
    again = windows(tick, 0)
    far = windows(22*stage, -36*stage)
    requests = sorted(first + again + far)
    engine, raw = sample(row, requests, backend)
    seen = dict(zip(requests, raw))
    assert [seen[w] for w in first] == [seen[w] for w in again]
    idle = sample(initial(0, ''), first, 'python')[1]
    # Above the moving command the older track is unrestricted.
    for w, baseline, size in zip(far, idle, (60, 56, 42, 39, 24, 6, 3)):
        assert seen[w][:size] == baseline[:size]
    return engine, tick, stage, 22*stage


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='?', default='116081')
    parser.add_argument('--q', type=int, default=0)
    parser.add_argument('--count', type=int, default=5)
    parser.add_argument('--change', choices=('store', 'control', 'rewrite'))
    parser.add_argument('--stage', type=int, default=0)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--return-check', action='store_true',
                        help='also replay the fixed million-tick return example')
    args = parser.parse_args()
    edit = (args.stage, args.change) if args.change else None
    engine, visits = replay(args.q, args.program, args.count, args.backend, flip=edit)
    print(engine, 'diagnostic' if edit else 'ordinary')
    print('stage tick table D-stored command D-second E-second next')
    for k, t, f, *data in visits:
        print(k, t, f'{f:x}', *data)
    if args.return_check:
        runner, tick, k, launch = return_check(args.backend)
        print(runner, 'return at tick', tick, 'and stage', k, 'at tick', launch)
