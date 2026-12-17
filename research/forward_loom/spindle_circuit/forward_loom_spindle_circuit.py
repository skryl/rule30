"""Compare Bobbin tapes to the quiet NAND stages and the final stationary alarm."""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom.spindle.forward_loom_spindle import (ALTERNATE, ANCHOR, ARRIVE, CODE, DELAY, ENTRY,
                                  PERIOD, PREPARE, PROGRAM, REST, Row, SPATIAL,
                                  START, STRIDE, TABLE, advance, bit, decode, load,
                                  pack_turn, packet, raw, reference, sample, slots)

CYCLE = (1, 1, 20, 2, 0, 6, 4)
MERGE = (4, 8, 1, 13, 3, 16, 11)
RELAY = (4, 1, 6, 2, 6, 0, 20)
PUBLISH = (6, 23, 6, 2, 3, 6, 2)
LOAD = (0, 0, 4, 4, 6, 8, 8)
SHIFT = (20, 25, 6, 6, 3, 8, 11)
PREFIX = PROGRAM["pair"]*2+CYCLE*3+MERGE


def operation(op):
    return ((0,), (2, 0), False) if op == 13 else decode(op)


def step(op, i):
    pre, post, alternate = operation(op)
    return advance(post, (ALTERNATE if alternate else ARRIVE)[advance(pre, i)])


def commands(n):
    return PREPARE+(PREFIX+RELAY)*n+PREFIX+PUBLISH+LOAD+PROGRAM["pair"]*2+PROGRAM["tail"]*6


def residual(j, bits):
    a, b = bits[:2]
    if j == 0:
        return bit(a)+bit(b)+"0"
    if j == 1:
        return bit(a)+"0"+bit(b)
    if j == 2:
        return "0"+bit(a)+bit(b)
    table = ((0, 6, 1, 8), (0, 3, 6, 1), (0, 1, 3, 4))
    return REST[table[min(j-3, 2)][int(a+b, 2)]]


def run(bits, n=0, edit=False):
    if len(bits) != 3 or set(bits)-set("01") or n < 0:
        raise ValueError("supply three bits and a nonnegative loop count")
    if edit and (bits != "111" or n):
        raise ValueError("the single-site diagnostic takes 111 without a feedback prefix")
    a, b, c = map(int, bits)
    phase = ENTRY[4*a+b+2*c]
    phases = [phase]
    flips = []

    def execute(ops):
        nonlocal phase
        for op in ops:
            phase = step(op, phase)
            phases.append(phase)

    execute(PREPARE)
    if phase != CODE[int(bits, 2)]:
        raise AssertionError("startup")
    for k in range(n+1):
        s = slots(phase)
        tape = residual(0, s)
        for j in range(7):
            v = slots(phase)
            if v[2] != s[2] or tape != residual(j, v):
                raise AssertionError(("stage", k, j, v, tape))
            for word in TABLE:
                tape = tape[1:]+(word if tape.startswith("1") else "")
            execute(PREFIX[7*j:7*j+7] if j != 6 else PUBLISH if k == n else RELAY)
        e = str(int(not tape))
        expected = str(1-int(s[2]))+"0"+e if k == n else e+s[2]+e
        if slots(phase) != expected:
            raise AssertionError(("answer", slots(phase), expected))
    if edit:
        if phase != 3:
            raise AssertionError("wrong patch site")
        phase, e = 0, "1"
        flips.append((DELAY+STRIDE*7, 7))
    execute(LOAD)
    q = reference("nand", e+s[2], 8)
    if q.phases[5] != phase:
        raise AssertionError("consumer")
    phases.extend(q.phases[6:])
    return tuple(phases), tuple(flips), tuple(t+(7*n+8)*STRIDE for t in q.alarms)


@lru_cache(maxsize=1)
def panel(n, backend):
    y = pack_turn(*decode(0), "", backend)
    for op in reversed(commands(n)):
        y = pack_turn(*operation(op), y, backend)
    return load((327684,)*5, y, backend)


def replay(bits, n=0, edit=False, *, backend="auto"):
    phases, flips, expected = run(bits, n, edit)
    west = panel(n, backend)
    row = Row(west+raw(bits), 30-len(west))
    visits = [(65+PERIOD*j, packet(i)) for j, i in enumerate(phases)]
    locations = [(t+ANCHOR, START, len(SPATIAL)) for t, _ in visits[:-1]]
    points = sorted([(t, 0, len(w)) for t, w in visits]+locations)
    actual, words = sample(row, points, backend, flips=list(flips))
    data = dict(zip(points, words))
    for t, w in visits:
        if data[t, 0, len(w)] != w:
            raise AssertionError(("register", t))
    alarms = tuple(t for t, j, w in locations if data[t, j, w] == SPATIAL)
    if alarms != expected:
        raise AssertionError(("alarm", alarms, expected))
    return actual, visits[-1][0], alarms


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--loops", type=int, default=0)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    try:
        phases, flips, times = run(args.bits, args.loops, args.edit)
        print("registers", *(slots(i) for i in phases[5::7]))
        print("flips", flips, "alarms", times)
        if args.raw:
            print(replay(args.bits, args.loops, args.edit))
    except ValueError as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
