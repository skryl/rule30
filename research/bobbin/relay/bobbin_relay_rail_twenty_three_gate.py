"""A delayed one-cell AND gate on the 23-clock array.

This replay tries the first high at or after the eastern cutoff.
A success directly witnesses the first gap length used in the proof.
The finite budget may miss a late opening. It never classifies a
failed search as permanent suppression.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import EAST, WEST, board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def control(k: int) -> int:
    """First clock high at or beyond the 46k+3 cutoff."""
    if k < 0:
        raise ValueError("negative cycle count")
    start = 46*k+3
    return next(j for j in range(start, start+299) if EAST[j % 299] == "1")


def raw(k: int, selector: int, pin: int) -> Row:
    """The two inputs occupy just one site each. The eastern clock continues."""
    if selector not in (0, 1) or pin not in (0, 1):
        raise ValueError("expected binary inputs")
    p = control(k)
    n = (p//299+1)*299
    patch = list(board("0").data + EAST*(n//299))
    patch[372-5] = str(pin)
    patch[372+p] = str(1-selector)
    return Row("".join(patch), -372, WEST, EAST)


def trace(row: Row, end: int, *, backend="auto", flip_tick=None):
    """Observe the raw output, payload and live command in that order."""
    if end < 0 or (flip_tick is not None and not 0 <= flip_tick < end):
        raise ValueError("invalid time")
    flip = None if flip_tick is None else (flip_tick, flip_tick-4)
    return sample(row, ((t, t-6, 3) for t in range(end+1)), backend, flip=flip)


@dataclass(frozen=True)
class Gate:
    k: int
    tick: int
    bias: int

    def seed(self, selector: int, operand: int) -> Row:
        return raw(self.k, selector, operand ^ self.bias)


def find(k: int, epochs: int, *, backend="auto") -> Gate:
    """Select the first 46-tick boundary that passes the operand."""
    if epochs < 1:
        raise ValueError("expected a positive epoch bound")
    dates = [(46*j, 46*j-6, 1) for j in range(epochs+1)]
    a, b = [sample(raw(k, 1, pin), dates, backend)[1] for pin in (0, 1)]
    for j, (u, v) in enumerate(zip(a, b, strict=True)):
        if u != v:
            return Gate(k, 46*j, 1 ^ int(u))
    raise LookupError(f"no opening observed on this pin through tick {46*epochs}")


def replay(gate: Gate, *, backend="auto"):
    """Return four independent runs from the indicated one-cell inputs."""
    traces = {}
    for s, b in product((0, 1), repeat=2):
        engine, traces[s, b] = trace(gate.seed(s, b), gate.tick, backend=backend)
    return engine, traces


def trigger(traces) -> int:
    """First discrepancy in the command, used only for the causal check."""
    commands = zip(traces[0, 0], traces[1, 0], strict=True)
    return next(t for t, (x, y) in enumerate(commands) if x[2] != y[2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=5)
    parser.add_argument("--epochs", type=int, default=50)
    args = parser.parse_args()
    gate = find(args.k, args.epochs)
    engine, traces = replay(gate)
    t = trigger(traces)
    print(f"{engine}, selector site {control(args.k)}, payload site -5, payload bias {gate.bias}")
    print(f"command at site {t-4}, tick {t}, output at site {gate.tick-6}, tick {gate.tick}")
    print("s b   x5 x4 x3   next x5   sampled x5")
    for (s, b), values in traces.items():
        print(s, b, " ", "  ".join(values[t]), "     ", values[t+1][0], "      ", values[-1][0])


if __name__ == "__main__":
    main()
