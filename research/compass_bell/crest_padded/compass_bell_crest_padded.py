"""Finite frame reconstruction and two independent local detectors on aligned tables."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_aligned import compass_bell_crest_aligned as aligned
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


def width(p):
    return max(2, max(map(len, p.rules)))


def offset(p, n, d):
    return max(1, n)*sum(width(p)**j for j in range(d))


def address(p, mark, w):
    size = len(p.rules)
    lines = aligned.routing(p, mark, len(binary(w)) % size)
    out = []
    for d, route in enumerate(lines):
        out.extend("0"+(b if i % size in route else "0")+"0" for i, b in enumerate(w))
        out.append("000"*(max(1, len(w))*width(p)**d-len(w)))
    out.extend(b+"0"+b for b in w)
    return "".join(out)


def frame(p, w, d):
    """Passive evaluation of padded cells. A dash represents a gap."""
    cells = w or "-"
    q = 0
    for _ in range(d):
        out = []
        for b in cells:
            out.append((p.rules[q] if b == "1" else "").ljust(width(p), "-"))
            if b != "-":
                q = (q+1) % len(p.rules)
        cells = "".join(out)
    return q, cells


def read(p, observation):
    recovered = scope.recover(observation)
    if recovered is None:
        return None
    z, k = recovered
    n = len(z)//3//(offset(p, 1, len(p.rules))+1)
    w = z[len(z)-3*n::3]
    d = next((j for j in range(k+1) if offset(p, n, j) == k), 0)
    return frame(p, w, d)


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    command: int | None
    generation: int | None
    sign: int | None
    alarm: int | None
    decoded: tuple[tuple[int, str], ...]


def replay(p, mark, w, depth, backend="auto"):
    """Observe one uninterrupted trajectory, then compare with direct CTS steps."""
    if depth < 0:
        raise ValueError("negative final checkpoint")
    z = address(p, mark, w)
    row = scope.board(z)
    final = max(depth, len(p.rules))
    through = 286*offset(p, len(w), final)+40
    checkpoints = {}
    for d in range(depth+1):
        k = offset(p, len(w), d)
        r = scope.radius(len(z), k)
        checkpoints[286*k] = (-r, 2*r+1)
    windows = [(t, *checkpoints.get(t, (-2, 20))) for t in range(through+1)]
    mode, rows = sample(row, windows, backend)
    frames = []
    sign = alarm = None
    for t, bits in enumerate(rows):
        if t in checkpoints:
            if sign is None:
                frames.append(read(p, bits))
            r = len(bits)//2
            bits = bits[r-2:r+18]
        if sign is None and bits[15:] == "11101":
            sign = t
        if alarm is None and bits[:4] == "0011":
            alarm = t
    for i in range(offset(p, len(w), len(p.rules))):
        if rows[11+286*i][15:] != "1110"+z[3*i+1]:
            raise AssertionError(("physical request", i))
        if z[3*i+1] == "1":
            break
    command, generation, _ = aligned.source(p, mark, w)
    if (sign is None) != (command is None) or alarm != (None if sign is None else sign+29):
        raise AssertionError(("local reports", sign, alarm, command))
    if sign is not None:
        lo = 286*offset(p, len(w), generation)
        hi = 286*offset(p, len(w), generation+1)
        if not lo <= sign < alarm < hi:
            raise AssertionError(("interval", lo, sign, alarm, hi))
    if len(frames) != 1+(depth if generation is None else min(generation, depth)):
        raise AssertionError(("missing frame", len(frames)))
    phase, tape = 0, w
    for d, state in enumerate(frames):
        if state != frame(p, w, d) or (state[0], state[1].replace("-", "")) != (phase, tape):
            raise AssertionError(("decoded", d, state, phase, tape))
        for phase, tape in p.states(tape, len(tape), phase):
            pass
    return Result(mode, len(row.data), command, generation, sign, alarm, tuple(frames))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="10")
    parser.add_argument("--rules", default="01,1")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = Program(tuple(args.rules.split(",")))
    print(replay(table, args.mark, args.tape, args.depth, args.backend))
