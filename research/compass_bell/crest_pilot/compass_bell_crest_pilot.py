"""A fixed alarm for the proof plan pilot on every tape."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary

PILOT = Program(("10", "01", ""))


def requests(w):
    """Three tests per input one using residues only."""
    qs = [i % 3 for i, b in enumerate(binary(w)) if b == "1"]
    m, n = len(w) % 3, len(qs) % 3
    lines = []
    for d in range(3):
        line = []
        for j, q in enumerate(qs):
            a, b = (m+2*j) % 3, (m+2*n+2*j) % 3
            line.append("1" if (q, q+a, q+a+b)[d] % 3 == 2 else "0")
        lines.append("".join(line).ljust(max(1, len(w))*2**d, "0"))
    return "".join(lines)


def address(w):
    return "".join("0"+b+"0" for b in requests(w))+"".join(b+"0"+b for b in w)


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    command: int | None
    generation: int | None
    sign: int | None
    alarm: int | None
    decoded: tuple[tuple[int, str], ...]


def replay(w, depth=0, backend="auto"):
    if depth < 0:
        raise ValueError("negative checkpoint depth")
    z = address(w)
    row = scope.board(z)
    slots = requests(w)
    final = max(286*len(slots), 286*padded.offset(PILOT, len(w), depth))+40
    points = {}
    for d in range(depth+1):
        k = padded.offset(PILOT, len(w), d)
        r = scope.radius(len(z), k)
        points[286*k] = (-r, 2*r+1)
    windows = [(t, *points.get(t, (-2, 20))) for t in range(final+1)]
    mode, rows = sample(row, windows, backend)
    first = alarm = None
    frames = []
    for t, bits in enumerate(rows):
        if t in points:
            if first is None:
                frames.append(padded.read(PILOT, bits))
            r = len(bits)//2
            bits = bits[r-2:r+18]
        if first is None and bits[15:] == "11101":
            first = t
        if alarm is None and bits[:4] == "0011":
            alarm = t
    for i, b in enumerate(slots):
        if rows[11+286*i][15:] != "1110"+b:
            raise AssertionError(("pin", i))
        if b == "1":
            break
    command, gen, _ = padded.aligned.source(PILOT, 2, w)
    if (first is None) != (gen is None) or alarm != (None if first is None else first+29):
        raise AssertionError(("reports", command, gen, first, alarm))
    if gen is not None:
        low = 286*padded.offset(PILOT, len(w), gen)
        high = 286*padded.offset(PILOT, len(w), gen+1)
        if not low < first < alarm < high:
            raise AssertionError(("interval", gen, first, alarm))
    last = depth if gen is None else min(gen, depth)
    if frames != [padded.frame(PILOT, w, d) for d in range(last+1)]:
        raise AssertionError(("frames", frames))
    return Result(mode, len(row.data), command, gen, first, alarm, tuple(frames))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="100")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tape, args.depth, args.backend))
