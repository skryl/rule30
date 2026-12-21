"""A ten-state scan using 19 irregularly spaced physical counts.

The sensor returns a new count, including two credits for the controller.
The software programmer assigns every destination a fixed charge. The
counter selects its own branch at run time. All inverse histories are fixed.
"""
from argparse import ArgumentParser
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as trigger
from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow
from research.general.complexity.sweep import Branch, ON, PAD, DEBIT, trace
from research.general.complexity.three import Segments, shifted, sample_marks, dependencies


POSITIONS = (0, 1, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25)
N, SHIFT, CAP = 10, 2, 27
FRONT = "00000000000212"
RAW = int("36845a5d8c5349bb3c4c33448e889caa0100398bb8b76a59e9f7772414df0a"
          "6d68f1870a496e01658082a457da3ca753882e44", 16)
PRELUDE = (
    "20200121220122012201212121212120200121202001212020212002020202020202"
    "12202121222021220122020012121212122002120202020202012221212200212212"
    "12121212121202020202002020012120200122012212012120012122000202012221"
    "20021220122020021220122020021220122020021220122020021220122020021220"
    "1220"
)
BACK = "11100030000"
TRIGGER_TICKS = 576
TRIGGER_WIDTH = 854
TICKS = TRIGGER_TICKS + (2*CAP+1)*flow.TICKS
WIDTH = TRIGGER_WIDTH + (2*CAP+1)*flow.WIDTH

# The first layer uses the two highest destinations. Taking the high
# branch on the first step visits every remaining counter position.
DEMO = (
    tuple(Branch(0, 8, 9) for _ in range(N)),
    tuple(Branch(1+(i % 2), 1, 0) for i in range(N)),
)


def append_trigger(builder):
    trigger.append_fields(builder, FRONT, 13)
    builder.append(RAW, 406, PRELUDE[::-1])
    trigger.append_fields(builder, BACK, 12)


def response(i):
    """The physical result of testing POSITIONS[i], before the debit."""
    if not 0 <= i < len(POSITIONS):
        raise ValueError("invalid logical count")
    return POSITIONS[max(0, i-1)] + SHIFT, int(i == 0)


def local():
    """Check the field for all required input markers with their tails open."""
    head, start = trigger._pass(FRONT, trigger.REGISTER[0])
    if head != 13:
        raise ValueError("entry")
    for i, count in enumerate(POSITIONS):
        signal = trigger._active(RAW, 406, trigger.prime.Q*count + start)
        if not signal.startswith(PRELUDE):
            raise ValueError(("sensor", i))
        extra, marker = trigger._pass(BACK, signal[len(PRELUDE):])
        expected, bit = response(i)
        if extra != expected+12 or not marker.startswith(trigger.REGISTER[bit]):
            raise ValueError(("output", i, extra, marker))


def actions(index, vertex):
    """The Trim.code block for a single vertex of the sparse schedule."""
    if not all(0 <= i < N for i in (index, vertex.low, vertex.high)) or vertex.key < 0:
        raise ValueError("invalid vertex")
    after = N-1-index
    a, b = POSITIONS[after+vertex.low], POSITIONS[after+vertex.high]
    choose = flow.Inst(vertex.key, "1111", "0001" if a <= b else "0010")
    return ([ON]*min(a, b) + [choose] + [ON]*abs(a-b) + [PAD]*(CAP-max(a, b))
            + [DEBIT]*SHIFT + [PAD]*(CAP-SHIFT))


def seed(layers, bits, backend="auto"):
    if any(bit not in (0, 1) for bit in bits) or any(len(l) != N for l in layers):
        raise ValueError("expected ten vertices per layer and binary data")
    builder = Segments()
    builder.append(trigger.HEAD[0], 16, "")
    for layer in layers:
        for i, vertex in enumerate(layer):
            if not 0 <= vertex.key < len(bits):
                raise ValueError("missing input")
            append_trigger(builder)
            block = actions(i, vertex)
            raw = "".join(flow.instruction(op.charge, op.next_bit,
                         0 if op.key is None else bits[op.key]) for op in block)
            builder.append(int(raw[::-1], 2), len(raw), trigger.HISTORY*(303*len(block)))
    builder.append(int(flow.TILES[0][:11][::-1], 2), 11, "")
    return shifted(builder, N*len(layers)*WIDTH, backend)


def read(row, layers, bits, backend="auto"):
    slots = N*len(layers)
    engine, flags, answer = sample_marks(row, slots, TICKS, WIDTH, TRIGGER_TICKS,
                                         TRIGGER_WIDTH, 12*(CAP+1), backend)
    counts = [0, *trace(layers, bits)] if layers else [0]
    if flags != [response(i) for i in counts[:-1]] or answer != int(counts[-1] == 0):
        raise RuntimeError(("unexpected trajectory", flags, counts, answer))
    return engine, flags, answer


def replay(layers, bits, backend="auto"):
    return read(seed(layers, bits, backend), layers, bits, backend)


def audit(backend="auto"):
    """Check all multiplexer inputs on the raw orbit and test initial pin usage."""
    words = []
    for bits in product((0, 1), repeat=3):
        row = seed(DEMO, bits, backend)
        engine, flags, answer = read(row, DEMO, bits, backend)
        if answer != bits[1+bits[0]]:
            raise RuntimeError(("incorrect selection", bits, answer))
        words.append(int(row.data, 2))
        print(engine, "".join(map(str, bits)), "answer", answer, "verified", len(flags), "visits")
    one, two, three = dependencies(words)
    print("Vary with at least one, two, three inputs", *(m.bit_count() for m in (one, two, three)))
    if two:
        ray = (two & -two).bit_length()-1
        print("First mixed site", -ray, "initial bits", "".join(str(w >> ray & 1) for w in words))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--audit", action="store_true", help="replay every input and check the wiring")
    args = parser.parse_args()
    if args.audit:
        audit(args.backend)
        return
    if len(args.bits) != 3 or set(args.bits)-set("01"):
        parser.error("the example requires three binary digits")
    local()
    engine, flags, answer = replay(DEMO, tuple(map(int, args.bits)), args.backend)
    print(engine, "verified", flags)
    slots = N*len(DEMO)
    print("cells", 27+slots*WIDTH, "ticks", 13+slots*TICKS,
          "site", slots*(TICKS-WIDTH)-13, "answer", answer)


if __name__ == "__main__":
    main()
