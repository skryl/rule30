"""Execute arbitrary two-bit updates through a fixed six-slot stop-card clock."""

from argparse import ArgumentParser
from ast import literal_eval
from itertools import product

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, NAND, tables
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import PAIR, ROOT, STOCK
from research.drum.pitch_logic_intake_delay.drum_pitch_logic_intake_delay import HIDDEN, LAUNCH, Slot, _ops
from research.drum.pitch_logic_intake_relay.drum_pitch_logic_intake_relay import _input, _lamp
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import _west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _read():
    text = (ROOT / "DrumPitchLogicIntakeALU.lean").read_text()
    suffixes = literal_eval(text.split("def tails : List Ops :=")[1].split("def delivery")[0].strip())
    text = (ROOT / "DrumPitchLogicIntakeALUCompiler.lean").read_text()
    code = int(text.split("def packed :=")[1].split("def decode")[0].strip(), 16)
    if len(suffixes) != 16 or {len(s) for s in suffixes} != {6} or code.bit_length() > 3072:
        raise ValueError("invalid ALU tables")
    return tuple(map(tuple, suffixes)), code


TAILS, CODE = _read()
SWAP = (0, 2, 1, 3)


def compile_update(update):
    if len(update) != 4 or any(not isinstance(i, int) or i not in range(4) for i in update):
        raise ValueError("expected four two-bit outputs")
    index = sum(v << (2*i) for i, v in enumerate(update))
    return tuple((CODE >> (12*index+4*i)) & 15 for i in range(3))


def move(g, u):
    b, q = divmod(u, 2)
    return 2*((g >> u) & 1)+(q ^ b)


def install(program, u, backend="auto", right="0"):
    """Each gate issues the same live stop and a quiet slot with six programmed blocks."""
    if not isinstance(u, int) or u not in range(4) or not program:
        raise ValueError("expected two bits and at least one instruction")
    gates = tuple(g for f in program for g in compile_update(f))
    stream = (LAUNCH + _ops(2)*48 + _ops(*TAILS[g]) for g in gates)
    seq = PAIR + tuple(q for both in stream for q in both) + tables()[0][0]
    west = _west(seq, backend)
    a, c = divmod(u, 2)
    packet = STOCK ^ (a << 22) ^ (c << 61)
    row = Row(west + f"{packet:02540b}"[::-1], -7-len(west), "0", right)
    return row, seq, gates


def replay(program, u, backend="auto", right="0", *, writes=None):
    """Return the raw instruction states and all slot samples.

    u = 2*a+c encodes sites +15 and +54, so the incoming pair is
    (c,a). An optional intervention indexed by instruction j writes
    only the data lamp of its first live slot, after sampling it.
    """
    program = tuple(tuple(f) for f in program)
    writes = {} if writes is None else dict(writes)
    if any(j not in range(len(program)) or v not in (0, 1) for j, v in writes.items()):
        raise ValueError("writes require an instruction number and one bit")
    row, seq, gates = install(program, u, backend, right)
    a, c = divmod(u, 2)
    expected = [2*c+a]
    flips = []
    for j, f in enumerate(program):
        b, q = divmod(expected[-1], 2)
        v = writes.get(j, b)
        if v != b:
            flips.append(_lamp(6*j, 8)[:2])
        expected.append(f[2*v+q])

    n = 6*len(program)
    inputs = [(0, 15, 1), (0, 54, 1), (485, -217, 1)]
    turns = [(13*i, -26-6*i, 19) for i in range(len(seq)-1)]
    heads = [(*_input(i)[:2], 6) for i in range(n+1)]
    packets = [(t-17, x-6, 20) for t, x, _ in heads]
    pins = [(t+39*j, x-18*j, 1) for t, x, _ in heads[:-1] for j in range(1, 54)]
    lamps = [_lamp(i, k) for i in range(n) for k in range(9)]
    reports = [(t+39, x-18, 1) for t, x, _ in lamps]
    points = sorted(set(inputs+turns+heads+packets+pins+lamps+reports))
    name, bits = sample(row, points, backend, flips=flips)
    raw = dict(zip(points, bits))
    if "".join(raw[p] for p in inputs) != f"{a}{c}{a}":
        raise AssertionError(("admission", u))
    for i, point in enumerate(turns):
        if int(raw[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, raw[point], seq[i]))
    for point in pins:
        if raw[point] != "0":
            raise AssertionError(("interior pin", point))

    trace, history = [], []
    state = expected[0]
    for i in range(n+1):
        word = raw[heads[i]]
        b, q = int(word[0]), int(word[3])
        if not i % 6:
            trace.append(2*b+q)
        if i % 2 == 0:
            packet = ENTRY[state]
            if 2*b+q != state or int(word[5]) != 1-(b & q):
                raise AssertionError(("gate", i, word, state))
        else:
            packet = HIDDEN[2*v+(old_q ^ v)]
            if b != 0 or q != (old_q ^ v):
                raise AssertionError(("delivery", i, word, v, old_q))
        if int(raw[packets[i]][::-1], 2) != packet:
            raise AssertionError(("packet", i, packet))
        if i == n:
            break
        data = "".join(raw[x] for x in lamps[9*i:9*i+9])
        alarm = "".join(raw[x] for x in reports[9*i:9*i+9])
        if data != "0"*8+str(b) or alarm != str(b & (1-q))+"0"*8:
            raise AssertionError(("stop card", i, data, alarm))
        history.append(Slot(b, q, data, alarm))
        if i % 2 == 0:
            old_q = q
            v = writes.get(i//6, b) if i % 6 == 0 else b
            state = move(gates[i//2], 2*v+q)
    if trace != expected:
        raise AssertionError(("instruction trace", trace, expected))
    return name, trace, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="all 256 maps on all four inputs")
    parser.add_argument("--input", choices=("00", "01", "10", "11"))
    parser.add_argument("--write", type=int, nargs=2, metavar=("INSTRUCTION", "BIT"), action="append")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.all:
        if args.input is not None or args.write:
            parser.error("--all checks the ordinary orbit on all inputs")
        for f in product(range(4), repeat=4):
            for u in range(4):
                name, _, _ = replay([f], u, args.backend)
        print(name, "all 1,024 unedited instructions passed")
    else:
        for u in range(4) if args.input is None else [int(args.input, 2)]:
            name, trace, slots = replay([NAND, SWAP], u, args.backend, writes=args.write)
            print(name, f"{u:02b}", "states", [f"{s:02b}" for s in trace],
                  "front", "".join(str(s.front) for s in slots))
