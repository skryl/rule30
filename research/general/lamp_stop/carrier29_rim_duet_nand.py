"""Two NANDs sharing a raw computed bit, then independently loaded NANDs.

All input bits are in the initial row. The western installer uses only
the additional literal word. Optional diagnostics flip one of the two
live legs, or one later literal, after sampling its contact tick.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_wildcard as wire
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

relay = wire.relay
bridge = relay.bridge


class Report(NamedTuple):
    engine: str
    first: str
    results: tuple[int, ...]
    signal: int
    selected: int
    next_high: int


def nand(a, b):
    return 1-(a & b)


def code(bits):
    if len(binary(bits)) != 3:
        raise ValueError("expected three input bits")
    a, b, c = bits
    return f"0010111001{a}0{b}000{1-int(c)}"


def plate(bit):
    return f"001{1-int(bit)}00"


@lru_cache(maxsize=8)
def install(literals):
    binary(literals)
    payload = relay.line(wire.SCRUB, wire.decoder())
    for bit in reversed(literals):
        payload = bridge._restore(payload, 3, "010", False)+plate(bit)
    payload = relay.line("20", payload)
    payload = relay.line("1", bridge._restore(payload, 1, "1", False))
    return bridge._restore(payload, 8, "01012121", False)


def board(bits, literals="", *, extra="", right="0"):
    patch = install(literals)
    return Row(patch+code(bits)+binary(extra), -len(patch), "0", right)


def observe(bits, literals="", *, extra="", right="0", left_leg=False, right_leg=False,
            edit=None, backend="auto"):
    if edit is not None and not 0 <= edit < len(literals):
        raise ValueError("expected a literal index")
    row = board(bits, literals, extra=extra, right=right)
    lead = [(t, t, 2) for t in range(8)]
    first = (8, 8, 3)
    ports = [(12+3*i, 6-3*i, 1) for i in range(len(literals)+1)]
    plates = [(t, x-6, 6) for t, x, _ in ports[:-1]]
    edge = bridge.Stage(ports[-1][0]+len(wire.SCRUB), 7+6*len(literals)+2*len(wire.SCRUB), 1)
    code = relay.FINAL
    width = len(code.plate)
    sig = [edge.window(j, 1, 2) for j in range(40)]
    output = bridge.Stage(edge.start+code.ticks+632+22712+bridge.q.base(0),
                          edge.ray+width+914+31344+9717, 1)
    exit_cell = output.window(8, -10, 1)
    history = [edge.window(j, 1-width, 2)
               for j in range(code.ticks+max(map(len, bridge.q.pair.MARK)))]
    windows = sorted({*lead, first, *ports, *plates, *sig, *history, exit_cell})
    changes = []
    if left_leg:
        changes.append((8, 8))
    if right_leg:
        changes.append((8, 10))
    if edit is not None:
        t, x, _ = ports[edit]
        changes.append((t, x-3))
    engine, words = sample(row, windows, backend, flips=changes)
    raw = dict(zip(windows, words, strict=True))

    def trits(keys):
        return "".join(str(min(int(raw[k], 2), 2)) for k in keys)

    if trits(lead) != "02021212":
        raise AssertionError("first gate changed the prehistory")
    if any(raw[k] != plate(b) for k, b in zip(plates, literals, strict=True)):
        raise AssertionError("missing operand")
    trace = trits(history)
    if trace[:code.ticks] != (bridge.q.rim.CLOCK*14)[code.phase:code.phase+code.ticks]:
        raise AssertionError("wrong decoder history")
    selected = int(trace[code.ticks] == "1")
    if not trace[code.ticks:].startswith(bridge.q.pair.MARK[selected]):
        raise AssertionError("wrong flag")
    return Report(engine, raw[first], tuple(int(raw[k]) for k in ports),
                  relay.SIGNALS.index(trits(sig)), selected, int(raw[exit_cell]))


def check(report, bits, literals="", *, left_leg=False, right_leg=False, edit=None):
    a, b, c = map(int, bits)
    first = nand(a, b)
    if report.first != f"{first}{1-first}{first & c}":
        raise AssertionError("incorrect first stage")
    state = nand(first ^ left_leg, (1-first) | ((first & c) ^ right_leg))
    expected = [state]
    for i, bit in enumerate(literals):
        state = nand(state, int(bit) ^ (i == edit))
        expected.append(state)
    if report.results != tuple(expected):
        raise AssertionError("incorrect second stage or later gate")
    if report.signal != state:
        raise AssertionError("incorrect signature")
    if report.selected != state or report.next_high != state:
        raise AssertionError("wrong bank or register")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three independent input bits")
    parser.add_argument("--literals", default="", help="one bit per additional NAND")
    parser.add_argument("--left-leg", action="store_true", help="flip first NAND result")
    parser.add_argument("--right-leg", action="store_true", help="flip the masked third input")
    parser.add_argument("--edit", type=int, help="toggle one additional literal")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    opts = dict(left_leg=args.left_leg, right_leg=args.right_leg, edit=args.edit)
    report = observe(args.bits, args.literals, backend=args.backend, **opts)
    check(report, args.bits, args.literals, **opts)
    print(report)


if __name__ == "__main__":
    main()
