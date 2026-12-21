"""Any raw cell directly drives a line of OR/NOR gates and a command bank.

Insert a zero gap of even length immediately east of the apparatus to
bring the input to the first gate after a chosen delay. Beyond the input
all sites are arbitrary. The same western material applies to every input.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_mediator as relay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

bridge = relay.bridge
SCRUB = relay.ADAPTER[:18]+relay.ADAPTER
WORDS = dict(zip("IN01", ("220", "222", "322", "320"), strict=True))


class Report(NamedTuple):
    engine: str
    gates: tuple[int, ...]
    operands: tuple[int, ...]
    signal: int
    selected: int
    next_high: int


def sequence(program):
    if not isinstance(program, str) or set(program)-WORDS.keys():
        raise ValueError("use instructions I N 0 1")
    return "".join(WORDS[c] for c in program)


@lru_cache(maxsize=1)
def decoder():
    code = relay.FINAL
    payload = bridge._sensor("", 0, False)
    payload = bridge._bank(relay.IDENTITY, payload, False)
    return bridge._undo(payload, code.phase, code.ticks, False)+code.plate


@lru_cache(maxsize=8)
def patch(program="", delay=0):
    if not isinstance(delay, int) or delay < 0:
        raise ValueError("expected nonnegative delay")
    payload = relay.line(sequence(program)+SCRUB, decoder())
    return bridge._restore(payload, delay, "0", False)


def board(bits, program="", *, delay=0, right="0"):
    if not binary(bits):
        raise ValueError("missing raw input bit")
    payload = patch(program, delay)
    return Row(payload+"00"*delay+bits, -len(payload), "0", right)


def observe(bits, program="", *, delay=0, right="0", edit=None, force=False, backend="auto"):
    """Each optional edit toggles one physical cell after sampling."""
    row = board(bits, program, delay=delay, right=right)
    if edit is not None and not 0 <= edit < len(program):
        raise ValueError("expected a gate index")
    code = relay.FINAL
    age = 3*len(program)+len(SCRUB)
    t, n = delay+age, 1+2*age
    w = len(code.plate)
    edge = bridge.Stage(t, n, 1)
    last = bridge.Stage(t+code.ticks+632+22712+bridge.q.base(0), n+w+914+31344+9717, 1)
    gates = [(delay+3*i, delay-3*i, 1) for i in range(len(program)+1)]
    operands = [(k, x-2, 2) for k, x, _ in gates[:-1]]
    signal = [edge.window(j, 1, 2) for j in range(40)]
    plate = edge.window(0, 1-w, w)
    history = [edge.window(j, 1-w, 2)
               for j in range(code.ticks+max(map(len, bridge.q.pair.MARK)))]
    output = last.window(8, -10, 1)
    order = sorted({*gates, *operands, *signal, plate, *history, output})
    flips = [(delay, delay)] if force else []
    if edit is not None:
        k, x, _ = gates[edit]
        flips.append((k, x-1))
    engine, data = sample(row, order, backend, flips=flips)
    raw = dict(zip(order, data, strict=True))

    def trits(keys):
        return "".join(str(min(int(raw[key], 2), 2)) for key in keys)

    if raw[plate] != code.plate:
        raise AssertionError("wrong decoder at contact")
    trace = trits(history)
    if trace[:code.ticks] != (bridge.q.rim.CLOCK*14)[code.phase:code.phase+code.ticks]:
        raise AssertionError("wrong decoder history")
    selected = int(trace[code.ticks] == "1")
    if not trace[code.ticks:].startswith(bridge.q.pair.MARK[selected]):
        raise AssertionError("wrong flag")
    return Report(engine, tuple(int(raw[k]) for k in gates),
                  tuple(int(raw[k], 2) for k in operands), relay.SIGNALS.index(trits(signal)),
                  selected, int(raw[output]))


def check(report, bits, program="", *, edit=None, force=False):
    state = int(bits[0])
    gates = [state]
    state ^= force
    for i, op in enumerate(program):
        state = relay.action(relay.SWAP[op] if i == edit else op, state)
        gates.append(state)
    if report.operands != tuple(int(WORDS[c][0]) for c in program):
        raise AssertionError("incorrect physical operands")
    if report.gates != tuple(gates):
        raise AssertionError("wrong gate results")
    if (report.signal, report.selected, report.next_high) != (state,)*3:
        raise AssertionError("incorrect signature, flag or next high bit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="raw bit and arbitrary remaining eastern sites")
    parser.add_argument("--program", default="", help="gate string over I N 0 1")
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--right", default="0", help="arbitrary eastern period")
    parser.add_argument("--force", action="store_true", help="flip raw input after sampling")
    parser.add_argument("--edit", type=int, help="flip the indicated literal after sampling")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    opts = dict(force=args.force, edit=args.edit)
    report = observe(args.bits, args.program, delay=args.delay, right=args.right,
                     backend=args.backend, **opts)
    check(report, args.bits, args.program, **opts)
    print(report)


if __name__ == "__main__":
    main()
