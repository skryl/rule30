"""Two-register dual predicates with a legal response to a one-cell edit.

The normal machine uses the unmodified dual reader and a two-copy table.
The optional short replay exercises the recovery port on a smaller test
fixture, independently of the doubled program's long physical sweep.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State, validate
from research.two_six.overview.two_six import sweep
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits, encode
from research.two_six.valve_dual.two_six_valve_dual import SYMBOL, Reader, boot, command, trace
from research.two_six.valve_dual_pulse.two_six_valve_dual_pulse import local, prepare
from research.two_six.valve_learn.two_six_valve_learn import Job, Port, lanes
from research.two_six.valve_loader.two_six_valve_loader import patch


def program(table):
    """Direct both exits to the intermediate copy, then use the original exits."""
    validate(table, State(0, 0, 0))
    n = len(table)
    return tuple((op,)+(n+i,)*len(args) for i, (op, *args) in enumerate(table))+tuple(table)


def word(x, y):
    """Digits of five times the ordinary prime product, with the usual padding."""
    if x < 0 or y < 0:
        raise ValueError("negative count")
    ds = (5,)
    for _ in range(x):
        ds = sweep("twice", ds)
    for _ in range(y):
        ds = sweep("triple", ds)
    return ds


def symbols(x, y):
    return tuple(SYMBOL[d] for d in word(2*x, 2*y))


def compile_row(table, state, cells=96):
    validate(table, state)
    return patch(encode(program(table), (state.pc, symbols(state.x, state.y))), cells)


# Literal response words for the new Boolean counts X and Y.
RESPONSES = ((1,), (5, 3, 3), (0, 5, 4), (4, 4, 1, 4, 4))


def latch(pulse, base, axis):
    """Capture one prior neighborhood, then the changed raw predicate."""
    if axis not in ("X", "Y"):
        raise ValueError("invalid register")
    other = base+2 if axis == "X" else base
    preview = local(pulse.row, pulse.sites[other])
    selected = base if axis == "X" else base+2
    hit = pulse.send(selected, True)
    bit = hit.row.read(pulse.sites[selected])
    low, high = (bit, preview) if axis == "X" else (preview, bit)
    return hit, RESPONSES[2*(1-low)+high]


class Recovery(NamedTuple):
    reader: Reader
    port: Port
    symbols: tuple
    protected: int


def settle(hit, base, axis, request, max_rays=DEFAULT_RAYS):
    """Reanchor on the selected ray. Start a new scanner on the changed row."""
    if axis not in ("X", "Y") or not request or any(d not in range(6) for d in request):
        raise ValueError("invalid recovery")
    kept = 1 if axis == "X" else 3
    width = base+kept
    _room(base+3*(len(request)+1), max_rays)
    port = Port(hit.row, hit.taps[:width], width, 0)
    reader = Reader(port.row, max_rays)
    reader.dest = base, 0
    # Initial positions for the two held clock taps and the moving probe lanes.
    reader.jobs.append(Job(0, lanes(port.taps, *reader.dest), 0, 0, width))
    target = bits((request[0], 7))[kept:]
    v = reader.move(port, target, 3-kept, *reader.dest)
    if reader.sites[:width] != port.taps:
        raise AssertionError("rediscovery failed at or above the edited ray")
    for d in request[1:]:
        v, _ = reader.write(v, d)
    tr = trace(v)
    payload = tuple(tr.letter(base+3*j) for j in range(len(request)))
    if payload != request or tr.letter(v.width) != 7:
        raise AssertionError("unsatisfied response")
    if any(tr.raw(j) != port.row.read(port.taps[j]) for j in range(width)):
        raise AssertionError("protected prefix changed")
    return Recovery(reader, v, payload, width)


def fixture(axis, cells=96, max_rays=DEFAULT_RAYS):
    """A short physical port test with the canonical low symbol and two pads."""
    table = (("dec"+axis, 0, 0),)
    reader, u = boot(patch(encode(table, (0, (SYMBOL[5],))), cells), max_rays)
    base = u.port.width
    b, _ = reader.write(u.port, SYMBOL[5])
    b, _ = reader.write(b, SYMBOL[0])
    pulse = prepare(reader, b, 0, bits((SYMBOL[0], 7)))
    return table, base, pulse


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--axis", choices=("X", "Y"), default="X")
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--port-test", action="store_true")
    args = parser.parse_args()
    if args.port_test:
        p, base, pulse = fixture(args.axis, args.cells, args.max_rays)
        i = base if args.axis == "X" else base+2
        old = pulse.send(i, False)
        hit, request = latch(pulse, base, args.axis)
        print("port test", "warning", pulse.now, "hit", hit.now, "depth", pulse.sites[i])
        result = settle(hit, base, args.axis, request, args.max_rays)
        print("sealed after", result.port.now, "protected", result.protected,
              "symbols", result.symbols)
        print("old", command(trace(old), p, 0, base), "new", command(trace(result.port), p, 0, base))
        return
    table = (("dec"+args.axis, 0, 0),)
    row = compile_row(table, State(0, args.x, args.y), args.cells)
    _, u = boot(row, args.max_rays)
    print("boot", u.port.now, "table", u.table, "command", u.command,
          "first symbol", u.operands(trace(u.port), 0)[0])


if __name__ == "__main__":
    main()
