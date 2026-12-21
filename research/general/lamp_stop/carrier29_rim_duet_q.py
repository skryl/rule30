"""Every 29-tick zero test meets a NAND on a four-ray returning plate.

Only one iteration feeds the preloaded program in this replay. Its
appointment is fixed by the caller. The count can expire later and the
same first NAND still consumes that separate departure on the same run.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_nand as gates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

wire = gates.wire
relay = gates.relay
bridge = gates.bridge

PLATES = ("1101", "1110")
PERIODS = ("20202122121220122012201220200", "20202001212120200121202002020")
TO_PAIR = str.maketrans("012", "021")


class Report(NamedTuple):
    engine: str
    startup: int
    departure: int
    raw: str
    nands: str
    program: str
    signal: int
    selected: int
    next_high: int


@lru_cache(maxsize=8)
def patch(size, index, operand, literals):
    if not 0 <= index <= size or operand not in (0, 1):
        raise ValueError("invalid appointment or operand")
    binary(literals)
    payload = relay.line(wire.SCRUB, wire.decoder())
    for bit in reversed(literals):
        payload = bridge._restore(payload, 3, "010", False)+gates.plate(bit)
    history = PERIODS[operand]*index+"20"
    payload = bridge._restore(payload, len(history), history.translate(TO_PAIR), False)
    payload += PLATES[operand]
    return bridge._undo(payload, 23+5*size, 6+488*size, False)


def source(bits, index, capacity):
    size = index+len(binary(bits)) if capacity is None else capacity
    if index < 0 or index+len(bits) > size:
        raise ValueError("expected a fitting nonnegative appointment")
    return ("1"*index+bits).ljust(size, "0")


def board(bits, index, operand=1, literals="", *, capacity=None):
    slots = source(bits, index, capacity)
    src = bridge.q.counter.board(slots)
    stock = patch(len(slots), index, operand, literals)
    return Row(stock+src.data, src.start-len(stock), "0", src.right)


def observe(bits, index, operand=1, literals="", *, capacity=None, backend="auto"):
    row = board(bits, index, operand, literals, capacity=capacity)
    size = len(source(bits, index, capacity))
    base = 6+488*size
    n = bridge.q.counter.port(size)
    dates = [base+29*i for i in range(size+1)]
    raw = [(t, t+1-n, 1) for t in dates]
    nands = [(t+2, t-1-n, 1) for t in dates]
    plates = [(t, t-3-n, 4) for t in dates]
    contact = dates[index]+2
    previous = [(t, t-3-n, 2) for t in range(base, contact)]
    ports = [(contact+3*i, contact-3-n-3*i, 1) for i in range(len(literals)+1)]
    extra = [(t, x-6, 6) for t, x, _ in ports[:-1]]
    age = len(wire.SCRUB)+3*len(literals)
    edge = bridge.Stage(contact+age, n+4+2*age, 1)
    code = relay.FINAL
    width = len(code.plate)
    signals = [edge.window(j, 1, 2) for j in range(40)]
    trace = [edge.window(j, 1-width, 2)
             for j in range(code.ticks+max(map(len, bridge.q.pair.MARK)))]
    exit_port = bridge.Stage(edge.start+code.ticks+632+22712+bridge.q.base(0),
                             edge.ray+width+914+31344+9717, 1)
    result = exit_port.window(8, -10, 1)
    keys = sorted({*raw, *nands, *plates, *previous, *ports, *extra, *signals, *trace, result})
    engine, data = sample(row, keys, backend)
    seen = dict(zip(keys, data, strict=True))

    def trits(windows):
        return "".join(str(min(int(seen[key], 2), 2)) for key in windows)

    inputs = "".join(seen[key] for key in raw)
    last = inputs.index("1")
    if any(seen[key] != PLATES[operand] for key in plates[:last+1]):
        raise AssertionError("NAND plate did not return")
    if trits(previous) != PERIODS[operand]*index+"20":
        raise AssertionError("receiver prehistory failed")
    if any(seen[key] != gates.plate(b) for key, b in zip(extra, literals, strict=True)):
        raise AssertionError("incorrect later literal")
    observed = trits(trace)
    if observed[:code.ticks] != (bridge.q.rim.CLOCK*14)[code.phase:code.phase+code.ticks]:
        raise AssertionError("decoder prehistory failed")
    selected = int(observed[code.ticks] == "1")
    if not observed[code.ticks:].startswith(bridge.q.pair.MARK[selected]):
        raise AssertionError("incorrect flag")
    return Report(engine, base, dates[last], inputs[:last+1],
                  "".join(seen[key] for key in nands[:last+1]),
                  "".join(seen[key] for key in ports), relay.SIGNALS.index(trits(signals)),
                  selected, int(seen[result]))


def check(report, bits, index, operand=1, literals=""):
    count = index+bits.count("1")
    if report.raw != "0"*count+"1" or report.departure != report.startup+29*count:
        raise AssertionError("incorrect departure")
    if report.nands != "1"*count+str(1-operand):
        raise AssertionError("incorrect repeated NAND")
    state = int(report.nands[index])
    expected = str(state)
    for bit in literals:
        state = gates.nand(state, int(bit))
        expected += str(state)
    if report.program != expected:
        raise AssertionError("incorrect later program")
    if (report.signal, report.selected, report.next_high) != (state,)*3:
        raise AssertionError("incorrect selection or new register")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("index", type=int, help="appointment in clock periods")
    parser.add_argument("--operand", type=int, default=1)
    parser.add_argument("--literals", default="")
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    task = (args.bits, args.index, args.operand, args.literals)
    report = observe(*task, capacity=args.capacity, backend=args.backend)
    check(report, *task)
    print(report)


if __name__ == "__main__":
    main()
