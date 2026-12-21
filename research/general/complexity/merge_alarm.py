"""Stationary acceptance for five-state scripts with irreversible fields."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.general.complexity import merge, mix


@dataclass(frozen=True)
class Receiver:
    panel: alarm.Panel
    pins: tuple

    def commands(self, values):
        return "".join(str(int(values[p])) for p in self.pins)

    def watch(self, values, backend="auto"):
        return self.panel.watch(self.commands(values), backend=backend)


def compile_program(program, *, capped=True):
    """The word appears iff the final state differs from label 2."""
    pieces = [merge.finger.START]
    length = len(pieces[0])
    rays, pins = [], []
    charge = 0
    for p, word in program:
        for c in word:
            if c in merge.PINS:
                rays.append(length + merge.PINS[c])
                pins.append(p)
            block = merge.field(c, 0)
            pieces.append(block)
            length += len(block)
            charge += merge.TICKS[c]//12
    panel = alarm.receiver("".join(pieces), charge, rays)
    return Receiver(alarm.guard(panel) if capped else panel, tuple(pins))


def graph(board, *, capped=True):
    """Success is the absorbing label 3. Omit the timed output conversion."""
    program = list(board.fields())
    if program.pop() != (1, "L"):
        raise ValueError("missing fixed output field")
    return compile_program(program, capped=capped)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--graph", action="store_true", help="large two-vertex mask demonstration")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--size", action="store_true")
    args = parser.parse_args()
    if args.graph:
        board = mix.compile_layout(2, 0, 1)
        layout = graph(board, capped=not args.size)
        cases = [("self-loop", board.values(1), False), ("target", board.values(2), True)]
    else:
        # First X sends label 2 to 4. L sends 4 to 1. A second L
        # maps 1 to 2 on low, 4 on high.
        layout = compile_program([(0, "0LL")], capped=not args.size)
        cases = [("low", [0], False), ("high", [1], True)]
    print(len(layout.pins), "pin copies, cutoff", layout.panel.cutoff, flush=True)
    if args.size:
        return
    for name, values, yes in cases:
        engine, t = layout.watch(values, args.backend)
        print(engine, name, "first match at sites 0..14", t, flush=True)
        if t != (layout.panel.cutoff-48 if yes else None):
            raise AssertionError("wrong stationary answer")


if __name__ == "__main__":
    main()
