"""Exact finite observations on a recurring, west-moving Rule 30 register."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.buffer.hidden_tile_buffer import COMMANDS, IDLE, LINE, PATCH, _inverse, _relay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _cross(data, clear):
    if not data:
        return PATCH[clear]
    return _relay(data, clear)[3 * 48:]


def install(commands, initial=True):
    """Return a finite representative of all required observation cones."""
    if not isinstance(commands, str) or set(commands) - set(COMMANDS):
        raise ValueError("expected commands from K, P, G, X")
    if initial not in (0, 1):
        raise ValueError("expected an initial bit")
    data = ""
    for c in reversed(commands):
        a, clear = COMMANDS[c]
        data = _inverse(_cross(data, clear), 782, IDLE)[3 * 782:] + LINE[a]
    source = 0xA0A9CA53F4 ^ (0 if initial else 32)
    data = _cross(data, 0) + f"{source:040b}"[::-1]
    left = -65 - 971 * len(commands)
    if left + len(data) != 40:
        raise AssertionError("wrong cone width")
    return Row(data, left, "0", "0")


@dataclass(frozen=True)
class Result:
    candidates: str
    outputs: str
    intervention: tuple[int, int] | None
    changed: str | None


def replay(commands, initial=True, *, clear=None, backend="auto"):
    row = install(commands, initial)
    if clear is not None and (not isinstance(clear, int) or not 0 <= clear < len(commands)
                              or commands[clear] not in ("G", "P")):
        raise ValueError("choose a Generate or Propagate command")
    samples = [(48, -12, 1)]
    for i in range(len(commands)):
        site = -17 - 141 * i
        t = 48 + 830 * i
        samples.extend([(t, site - 906, 906), (t + 782, site - 189, 65),
                        (t + 782, site - 119, 1), (t + 830, site - 136, 1)])
    if any(site - t < row.start for t, site, _ in samples):
        raise AssertionError("western crop enters an observation")

    def trace(flip):
        name, values = sample(row, samples, backend, flip=flip)
        b = int(initial)
        if int(values[0]) != b:
            raise AssertionError("initial register not written")
        candidates = ""
        outputs = ""
        for i, c in enumerate(commands):
            a, reset = COMMANDS[c]
            packet, patch, candidate, out = values[4 * i + 1:4 * i + 5]
            if packet != LINE[a] or patch != PATCH[reset]:
                raise AssertionError(("command changed", i))
            if int(candidate) != (b | a):
                raise AssertionError(("wrong candidate", i))
            b = 0 if reset or flip and clear == i else b | a
            if int(out) != b:
                raise AssertionError(("bad output", i))
            candidates += candidate
            outputs += out
        return name, candidates, outputs

    name, candidates, outputs = trace(None)
    flip = changed = None
    if clear is not None:
        if candidates[clear] == "1":
            flip = (830 * (clear + 1), -136 - 141 * clear)
            changed = trace(flip)[2]
        else:
            changed = outputs
    return name, Result(candidates, outputs, flip, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands")
    parser.add_argument("--initial", choices=[0, 1], type=int, default=1)
    parser.add_argument("--clear", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.commands, args.initial, clear=args.clear, backend=args.backend))
