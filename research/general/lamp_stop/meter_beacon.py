"""Stationary eight-tick output for a Rule 30 arithmetic program and literal wire."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twenty_three_program as program
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WORDS = ("01001001", "11010100")
CLOCK = "011100100100011110101011000010"


@dataclass(frozen=True)
class Layout:
    stand: int
    base: int
    limit: int

    def date(self, pulses, bit):
        """Last tick of the first word, used only to check the result."""
        return self.base + 30*pulses + 10*bit


def geometry(ops):
    """Independent of operands, initial carry and final answer."""
    ops = tuple(ops)
    _, t, ray, limit = list(program.positions(ops, 1))[-1]
    cost = sum(48 if op in program.TESTS else 540 for op in ops)
    stand = ray + 20*(cost+t+1)
    return Layout(stand, 12 + 30*(t//12+cost+t+1), limit)


def loaded(ops, carry=0):
    """The existing finite arithmetic encoder, translated to put the listener at zero."""
    ops = tuple(ops)
    row = program.install(ops, carry)
    return Row(row.data, row.start+geometry(ops).stand, row.left, row.right)


def wire(requests):
    """Ordinary period-20 stock with one independently writable bit per slot."""
    stock = program.WEST
    east = stock[:1]+stock[:0:-1]
    data = "".join(east[:8]+d+east[9:] for d in binary(requests))
    return Row(data, 0, stock[1:]+stock[:1], east)


def listen(row, through, *, backend="auto", flip=None):
    """Read only site zero at every tick. Return the earliest word and the trace.

    through is the simulation budget, not a phase supplied to the listener.
    A finite absence alone is not evidence of eternal silence.
    """
    name, cells = sample(row, ((t, 0, 1) for t in range(through+1)), backend, flip=flip)
    trace = "".join(cells)
    hits = [(i+7, bit) for bit, word in enumerate(WORDS) if (i := trace.find(word)) >= 0]
    return name, min(hits, default=None), trace


def execute(ops, carry=0, *, backend="auto", flip=None):
    """Assume legal debits. Decode the integer from elapsed time outside the CA."""
    ops = tuple(ops)
    layout = geometry(ops)
    name, hit, _ = listen(loaded(ops, carry), layout.date(layout.limit, 1),
                          backend=backend, flip=flip)
    if hit is None:
        raise ValueError("neither answer appeared within the legal-program bound")
    tick, bit = hit
    pulses, residual = divmod(tick-layout.date(0, bit), 30)
    if residual or not 0 <= pulses <= layout.limit:
        raise ValueError("output inconsistent with a legal program")
    return name, tick, bit, pulses


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("ops", nargs="*", help="e.g. 10+ 01+ 10- P 00+")
    p.add_argument("--carry", default=0, type=int, choices=(0, 1))
    p.add_argument("--wire", help="literal request bits, nearest first")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    if args.wire is not None:
        through = 12+30*len(args.wire)
        name, hit, _ = listen(wire(args.wire), through, backend=args.backend)
        print(name, "through", through, "first (last tick, bit)", hit)
        return
    name, tick, bit, pulses = execute(args.ops, args.carry, backend=args.backend)
    print(name, "site 0", WORDS[bit], "ends at", tick, "carry", bit, "pulses", pulses)


if __name__ == "__main__":
    main()
