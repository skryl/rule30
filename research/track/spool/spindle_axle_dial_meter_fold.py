"""A timing-only arithmetic handoff with an ordinary trit NOT after the wait."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter as meter
from research.track.spool.spindle_axle_dial_meter_cycle import bits, rewind, Q, SEAM

MASK = 0xFC43F1C43F10FC434F43263C41002
IDLE = 0x5210
Q2 = 0x9D36
NOT = 0xBDF7DD
PRELOAD = 0xE6961E


class Board(NamedTuple):
    row: Row
    start: int
    count: int


class Result(NamedTuple):
    engine: str
    signed_sum: int
    bit: int
    packet_tick: int
    normalized_tick: int
    final_tick: int
    final_word: int
    displayed: int


def record(f, d, sign):
    if sign not in meter.DELAY:
        raise ValueError("signed steps must be -1, 0 or 1")
    return dial.commands(meter.DELAY[sign])*512+dial.record(f, d)


def install(word, payload, program, width, preload, *, ordinal=0, pos=0):
    """Receiver initialization uses only tape width and start time."""
    x = dial.layout(word, payload, [], ordinal, pos)
    nominal = x.begin+(1752+3456*64)*len(program)+1080
    pre = rewind(bits((MASK << width) | preload, 120+width), nominal)
    receiver = pre+bits(SEAM, 24)
    bank = "".join(record(*e) for e in reversed(program))
    data = receiver+dial.commands("BPBMB")+bank+x.row.data[346:]
    assert len(data) == 144+width+1630+(2644+5216*64)*len(program)+len(x.row.data)-346
    return Board(Row(data), nominal, len(program))


def layout(word, payload, program, *, ordinal=0, pos=0):
    return install(word, payload, program, 24, PRELOAD, ordinal=ordinal, pos=pos)


def observe(board, *, backend="auto", flip=None):
    """A single moving marker locates the true count for either final bit.

    Read both possible q2 transfer sites. Sample the downstream trit
    and final data bit at the same dates for both inputs.
    """
    windows = []
    for k in range(board.count+1):
        t = board.start+6144*k
        windows.extend([(t, t+168, 16), (t+12, t+180, 16),
                        (t+102, t+102, 40), (t+117, t+117, 16)])
    engine, data = sample(board.row, windows, backend, flip=flip)
    for k in range(board.count+1):
        a, b, raw, out = data[4*k:4*k+4]
        assert int(raw[:24][::-1], 2) == NOT
        q = int(raw[24:][::-1], 2)
        if raw[39] == "0":
            assert q == IDLE
            continue
        value = 1-Q.index(q)
        assert int((a, b)[value][::-1], 2) == Q2
        t = board.start+6144*k
        return Result(engine, k, value, t+12*value, t+102, t+117,
                      int(out[::-1], 2), int(out[8]))
    raise ValueError("no marker inside the program-length bound")


def intervention(board, *, backend="auto"):
    result = observe(board, backend=backend)
    t = result.normalized_tick
    return observe(board, backend=backend, flip=(t, t+32))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("program", type=meter.parse, nargs="*")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--flip", action="store_true", help="flip only the normalized trit bit 8")
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.program, ordinal=args.ordinal, pos=args.pos)
    result = intervention(x) if args.flip else observe(x)
    print(result.engine, "sum", result.signed_sum, "bit", result.bit,
          "q2 at", result.packet_tick, "normalized at", result.normalized_tick)
    print("tick", result.final_tick, "word", hex(result.final_word),
          "display", result.displayed)
