"""Run a signed unary update and a simultaneous gate on a Rule 30 orbit."""

import argparse
from dataclasses import dataclass

from research.watch.program.watch_program import STABLE, hold, plan
from research.watch.store.watch_store import apply, assemble, left_cone
from research.general.watched.watched import WALL, locked, number, tick

BLOCK = 50
SAMPLE = 517720
RELEASE = (9, 3, 5, 1, 0, 0, 1, 0, 5, 3, 3, 3)
FINAL = (0, 59, 3)

# The row chooses subtraction. The column chooses the independent bit.
LAYOUT = (
    (21714, 40926162, 117578706, 62931154, 2002, 949202, 1160520722, 10240018,
     75504594, 282097234, 1234, 255736018, 1160527954, 10231122, 5144530, 13650),
    (60687442, 10355794, 521148370, 69344210, 532681810, 2078545746, 334249554, 1945900882,
     254834258, 1209038418, 118504274, 253761362, 561537618, 553399122, 32722, 29366098),
    (7763026, 1324883794, 5008338, 1155163154, 265974866, 61498386, 1056969042, 77735250,
     83766866, 4071250, 514225746, 963780818, 31732562, 3948370, 63054034, 37502802),
    (3675218, 293736466, 317988690, 565340370, 140784466, 1900297810, 492839250, 310640722,
     516428882, 69624146, 511861074, 641999058, 16528210, 62665554, 1238919762, 163733842),
    (127153234, 316802066, 654968018, 300811474, 4474834, 1132594194, 1122632914, 145518546,
     40383570, 263487314, 1959014354, 2097362, 1172197330, 3944402, 119549906, 17838034),
    (300692562, 266870354, 494941266, 494681682, 1268260434, 69213778, 144457298, 1306144722,
     1177302098, 243945490, 521548882, 58722642, 119538706, 8001362, 516456146, 929746),
    (500727378, 58722514, 243812306, 564414418, 4736978, 1248085970, 1997026322, 4222930,
     18632658, 1310748690, 141316050, 124142290, 250367954, 1886404818, 313282514, 72904658),
    (152658, 76161106, 329654354, 501620818, 255879378, 2007375954, 150489426, 15218514,
     130831442, 2013293138, 137761618, 604006994, 136733010, 939551314, 1207986770, 329779282),
    (307106898, 958428242, 1075991762, 619851794, 282605906, 74991442, 74474514, 666925906,
     41178322, 133723730, 288913746, 310660946, 156776786, 61736786, 477127698, 478302034),
    (158889554, 138966610, 2018002130, 1960980498, 161751378, 658006354, 4489170, 29654994,
     164656722, 550008402, 122176722, 8921298, 59013458, 977543506, 286424786, 562569426),
    (1051730, 66194514, 75920978, 655778834, 39744594, 310539346, 20316242, 163734546,
     264926802, 122577938, 1022894034, 7348178, 32638802, 979264530, 320085970, 151134162),
    (3154, 306717010, 139619346, 40120338, 236457042, 1135744594, 1843538, 1995186194,
     1952722962, 946090002, 996552722, 142614738, 1223434578, 522485458, 2120515282, 30285778),
    (479095122, 36335826, 605162514, 36178130, 153507794, 1166166354, 273567698, 508456978,
     295334098, 538603730, 271715346, 310905042, 300576978, 18510034, 71853074, 139330578),
    (260991314, 16411218, 1271032402, 5007954, 657986130, 1117416018, 167668306, 147614290,
     66729042, 1080194066, 63072850, 486304338, 1004169810, 956988434, 39479890, 63863826),
    (1341027410, 132283090, 238051410, 133591058, 70279250, 63732434, 662842194, 320895698,
     78667858, 1334868690, 36724818, 277770258, 1043357778, 1198280274, 9855186, 1990866),
    (9298, 137919570, 16254994, 118496722, 63051794, 9717458, 58731218, 72905682,
     277586, 79702738, 1166165714, 18761170, 16521938, 3940882, 156178, 302012242),
)


def load(g, h, a, b, extra=0):
    """The low word starts at site 1 + 7 * initial depth."""
    if not 0 <= g < 16 or not 0 <= h < 16 or a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("expected two opcodes, two bits and a nonnegative suffix")
    return LAYOUT[g][h] | (a << 15) | (b << 16) | (extra << 140)


def pack(depth, payload):
    """Bits are in increasing site order, so the first block is least significant."""
    if depth < 0 or payload < 0:
        raise ValueError("negative depth or payload")
    span = 7 * depth
    return (payload << span) | (BLOCK * ((1 << span) - 1) // 127)


def split(raw):
    if raw < 0:
        raise ValueError("negative word")
    depth = 0
    while raw & 127 == BLOCK:
        raw >>= 7
        depth += 1
    return depth, raw


def four(raw):
    for c in (0, 1, 1, 1):
        raw = tick(c, raw)
    return raw


def advance(depth, payload):
    """One counter step. A decrement at zero reports immediately."""
    if depth < 0 or payload < 0 or payload & 127 == BLOCK:
        raise ValueError("invalid counter state")
    if payload & 1:
        if not depth:
            return None
        changed = four(pack(1, payload))
        assert changed & 127 == 90
        return depth - 1, changed
    added, word = split(four(payload))
    assert added <= 3
    return depth + added, word


def cone(raw, ticks, left=None, flip=None):
    """Output the physical row from site -5 onwards, two blank ends outside the cone."""
    margin = ticks + 5
    if left is None:
        left = "".join(WALL[-i % 7] for i in range(margin + 1))
    else:
        left = left_cone(left, margin + 1).translate(bytes.maketrans(b"\0\1", b"01"))
    row = int(left, 2) | (raw << (margin + 1))
    for t in range(ticks + 1):
        if flip and t == flip[0]:
            assert not (row >> (margin + flip[1]) & 1)
            row ^= 1 << (margin + flip[1])
        yield row >> (margin - 5)
        row = (row << 1) ^ (row | (row >> 1))


def history(depth, payload, passes=84):
    """Check the entire growing suffix against the counter at every four ticks."""
    if passes < 0 or payload & 127 == BLOCK:
        raise ValueError("negative duration or unnormalized word")
    raw = pack(depth, payload)
    snapshot = []
    for t, row in enumerate(cone(raw, 4 * passes)):
        if t % 4 == 0:
            assert row >> 6 == pack(depth, payload)
            if raw:
                assert (row >> 6).bit_length() == raw.bit_length() + t
            snapshot.append((t, depth, payload))
            nxt = advance(depth, payload)
            if nxt is None:
                assert (row >> 5) & 3 == 2
                break
            depth, payload = nxt
        assert (row >> 5) & 3 != 2
    return snapshot


def gate(g, a, b):
    return (g >> (a + 2*b)) & 1


def steady(g, h, a, b, depth, pairs=2, extra=0):
    """The period-seven case. Check the result and the lane at every displayed return."""
    if pairs < 0:
        raise ValueError("negative delay")
    x = load(g, h, a, b, extra)
    u, q = gate(g, a, b), gate(h, a, b)
    visits = history(depth, x, 30 + 2*pairs)
    assert visits[1][1] == depth + 1
    if depth == 0 and u:
        assert visits[-1][0] < 120 and visits[-1][1] == 0 and visits[-1][2] & 1
        return visits
    m = 1 - u
    k = depth - u
    assert len(visits) == 31 + 2*pairs
    for t, d, y in visits[30:]:
        assert d == k + m and locked(y >> 1) and not y & 1
        assert (y >> 1 & 1) == q ^ m ^ (t // 4 & 1)
    for t, row in enumerate(cone(pack(depth, x), 120 + 8*pairs)):
        if t >= 121 and t % 4 == 1:
            v = q ^ int(t % 8 == 1)
            shifted = row >> (5 + 7*k)
            assert (shifted >> 7) & 1 == m
            assert (shifted >> 3) & 1 == m | v
            assert (shifted >> 8) & 1 == u | v
    return visits


def commands(pairs, ops):
    if pairs < 0:
        raise ValueError("negative delay")
    return hold(30 + 2*pairs) + RELEASE + assemble(ops, FINAL)


@dataclass(frozen=True)
class Trace:
    first: int | None
    stable: int | None
    visits: tuple
    accumulator: tuple


def replay(g, h, a, b, pairs=0, ops="", *, extra=0, change=None):
    """Depth one and a period-155 controller. A diagnostic edit is optional."""
    x = pack(1, load(g, h, a, b, extra))
    u, q = gate(g, a, b), gate(h, a, b)
    m = 1 - u
    if change is not None and (u != q or not 0 <= change < pairs):
        raise ValueError("the diagnostic requires equal gate results and a displayed pair")
    flip = None if change is None else (122 + 8*change, 2 + 14*m)
    cs = commands(pairs, ops)
    pulses = plan(cs)
    release = 120 + 8*pairs
    start = release + 45
    assert len(pulses) == start + 100*len(ops) + 65
    expected = release + (45 if m else 22) if q ^ int(change is not None) else None
    visits, acc = [], []
    state = m
    for t, row in enumerate(cone(x, len(pulses), left=cs, flip=flip)):
        if flip and t == flip[0]:
            x ^= 1 << (flip[1] - 1)
        assert row >> 6 == x
        if t <= release and t % 4 == 0:
            d, y = split(x)
            visits.append((t, d, y))
            if t == 4:
                assert d == 2
            if t >= 120 and t % 8 == 0:
                assert d == 2*m and locked(y >> 1)
                assert y >> 1 & 1 == (q ^ m ^ int(flip is not None and t > flip[0]))
        if start <= t <= start + 100*len(ops) and (t-start) % 100 == 0 and expected is None:
            i = (t-start) // 100
            assert locked(x >> 1) and x >> 1 & 1 == state
            acc.append((t, state))
            token = ops[i] if i < len(ops) else "?"
            if token in "01":
                assert row & 1 == int(token)
            state = apply(token, state)
            if state is None:
                expected = t + 1
        if (row >> 5) & 3 == 2:
            assert expected == t
            return Trace(t, None, tuple(visits), tuple(acc))
        if t == len(pulses):
            assert expected is None and x & 8191 in STABLE
            return Trace(None, t, tuple(visits), tuple(acc))
        assert row >> 5 & 1 == pulses[t]
        x = tick(pulses[t], x)
    raise AssertionError("missing terminal state")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("subtract", type=number, nargs="?", default=6)
    p.add_argument("output", type=number, nargs="?", default=8)
    p.add_argument("a", type=number, nargs="?", default=1)
    p.add_argument("b", type=number, nargs="?", default=0)
    p.add_argument("--pairs", type=int, default=5)
    p.add_argument("--depth", type=int, help="use the infinite period-seven controller")
    p.add_argument("--ops", default="1?", help="NAND with 0 or 1, test ?, clear -")
    p.add_argument("--change", type=int, help="flip the active site in this delay pair")
    p.add_argument("--sample", action="store_true", help="use the 517720 excursion")
    args = p.parse_args()
    if args.change is not None and (args.sample or args.depth is not None):
        p.error("the change is for a finite release program")
    data = args.subtract, args.output, args.a, args.b
    if args.sample or args.depth is not None:
        depth = args.depth if args.depth is not None else 3
        visits = history(depth, SAMPLE) if args.sample else steady(*data, depth, args.pairs)
        t, d, y = visits[-1]
        stop = (d == 0 and y & 1)
        first = t if stop else None
        stable = None if stop else t
        accumulator = ()
    else:
        out = replay(*data, args.pairs, args.ops, change=args.change)
        first, stable = out.first, out.stable
        visits, accumulator = out.visits, out.accumulator
    print("tick | depth | first seven payload bits")
    for i, (t, d, y) in enumerate(visits):
        if not i or visits[i-1][1] != d or t == 120 or y & 1:
            print(f"{t:4} | {d:5} | {y & 127:07b}")
    for t, bit in accumulator:
        print(f"site 2 at tick {t} = {bit}")
    if first is not None:
        print(f"first 01 at tick {first}")
    else:
        print(f"permanent silence proved by tick {stable}")


if __name__ == "__main__":
    main()
