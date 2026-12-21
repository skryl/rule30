"""A live threshold at a prescribed date and two literal operands.

Build orbit_fast first. The initializer uses the fee, pulse cutoff and
individual pins. The score never enters the initializer or readout plan.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_scan as scan
from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_cascade as cascade
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

tally = cascade.tally
fields = cascade.flag.fields
ENTRANCE = fields("200" + scan.MEDIUM.front)
PAD = fields("02")


@dataclass(frozen=True)
class Terminal:
    limit: int
    width: int
    phase: int
    spare: int
    reference: int
    period: int


WIDE = Terminal(32, 28, 1, 2, 0x8830C82, 8192)
COUPLED = Terminal(20, 24, 8, 2, 0x1D7D50, 512)
ISOLATED = Terminal(16, 27, 6, 3, 0x37ED87A, 2048)
PAIR = (Terminal(8, 29, 7, 1, 0x91E15B0, 4096),
        Terminal(8, 29, 7, 1, 0x11E15B0, 4096))
MODES = {"wide": WIDE, "coupled": COUPLED, "isolated": ISOLATED, "gate": PAIR[0]}


def shift(w, width, trits):
    """Move a finite prefix forward under a known trit sequence."""
    mask = (1 << width)-1
    for q in trits:
        w = (w ^ ((w << 1) | (w << 2) | ((1 << int(q))-1))) & mask
    return w


@lru_cache(maxsize=5)
def wheel(terminal):
    """List one orbit under Q. The two-tick offset exposes the literal pins."""
    state = terminal.reference
    out = []
    for _ in range(terminal.period):
        out.append(shift(state, terminal.width, scan.Q[:2]))
        state = shift(state, terminal.width, scan.Q)
    if state != terminal.reference:
        raise AssertionError("terminal cycle did not close")
    return tuple(out)


def load(terminal, age):
    return wheel(terminal)[-age % terminal.period]


def calibrate(age):
    """Select two layouts differing only at the penultimate cell."""
    for pads in range(54):
        low, high = (load(t, age+3*pads) for t in PAIR)
        if low >> 27 == 0 and (low ^ high) == 1 << 27:
            return pads
    raise AssertionError("no phase for the literal inputs")


@dataclass(frozen=True)
class Board:
    row: Row
    mode: str
    tick: int
    site: int
    pads: int
    polarity: int

    @property
    def probes(self):
        t, z = self.tick, self.site
        if self.mode == "wide":
            return [(t, z, 1)]
        if self.mode == "isolated":
            return [(t, z-1, 3), (t+1, z, 1)]
        return [(t, z, 3), (t+1, z+1, 1)]

    def observe(self, backend="auto", flip=False):
        """Optional intervention flips the control immediately after sampling."""
        if flip and self.mode not in ("isolated", "gate"):
            raise ValueError("choose isolated or gate for a control flip")
        position = self.site+(2 if self.mode == "gate" else 0)
        edit = (self.tick, position) if flip else None
        return sample(self.row, self.probes, backend, flip=edit)


def install(program, values, inputs, cutoff, mode="gate", d=0, e=None):
    """Compile uncomplemented source pins and the selected terminal.

    In gate mode d enables the conditional write and e is its target.
    The other three terminals accept e as an optional XOR input, with
    their clock-dependent polarity exposed in the returned metadata.
    """
    binary(inputs)
    terminal = MODES.get(mode)
    if terminal is None or not 0 <= cutoff <= terminal.limit:
        raise ValueError("invalid mode or cutoff")
    if d not in (0, 1) or e not in (None, 0, 1):
        raise ValueError("operands must be bits")
    if mode != "gate" and d:
        raise ValueError("only gate mode has an enable input")
    head = next(cascade.schedule(program, len(inputs), ()))
    age = head.fee+976+cutoff+terminal.spare
    pads = 0
    if mode == "gate":
        pads = calibrate(age)
        age += 3*pads
        terminal = PAIR[int(d)]
    raw = load(terminal, age)
    polarity = raw >> (terminal.width-1)
    if e is not None:
        raw ^= (polarity ^ int(e)) << (terminal.width-1)
    *ops, end = program.opcodes(values)
    if end != "?":
        raise AssertionError("missing tally delimiter")
    source = tally.weight.finger.START + "".join(map(tally.weight.block, ops))
    cards = "".join(cascade.ADD[int(b)] for b in inputs)
    data = source + cards + PAD*pads + ENTRANCE + f"{raw:0{terminal.width}b}"[::-1]
    if len(data) != head.start+48*pads+18886+terminal.width:
        raise AssertionError("unexpected boundary")
    tick = 12*age+terminal.phase-2
    site = tick-len(data)+1
    return Board(Row(data[::-1], 1-len(data)), mode, tick, site, pads, polarity)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--inputs", type=binary, default="1101")
    parser.add_argument("--mode", choices=tuple(MODES), default="gate")
    parser.add_argument("--cutoff", type=int, default=3)
    parser.add_argument("--enable", type=int, choices=(0, 1))
    parser.add_argument("--operand", type=int, choices=(0, 1))
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = tally.compile_terms((s, int(n)) for s, n in (args.term or ()))
    values = {name: int(bit) for name, bit in (args.bit or ())}
    d = int(args.mode == "gate") if args.enable is None else args.enable
    board = install(program, values, args.inputs, args.cutoff, args.mode, d, args.operand)
    engine, data = board.observe(args.backend, args.flip)
    print(engine, args.mode, "initial cells", len(board.row.data), "spacers", board.pads,
          "polarity", board.polarity, "diagnostic flip", args.flip)
    for (t, z, _), value in zip(board.probes, data):
        print(t, z, value)


if __name__ == "__main__":
    main()
