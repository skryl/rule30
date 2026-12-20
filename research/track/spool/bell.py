"""A vertical 00 on the unmodified two-pass board.

Jump to the return panel by the exact 24-row prefix calculation.
Then run the last 19 ticks forward, with and without a single edit.
Only the finite final light cone is needed, not a clock-sized patch.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.spool import back, lane
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.ring_scan.ring_scan import text
from research.track.spool.second import panels
from research.track.spool.track_spool import epoch, X


@dataclass(frozen=True)
class Report:
    panel: str
    parity: int
    ordinary: str
    changed: str
    spatial: tuple[str, str]
    backend: str


def last_cone(bits, backend="auto", *, literal=False):
    """Replay the actual west panel after the last input bit.

    Only 3 repeats are needed for the cone. The omitted copies preserve
    the 24 incoming carries exactly. The aligned parity bit, 11 from the
    east in the last group, is at site -19 at the start of this check.
    """
    word = text(panels(bits, r=3, literal=literal)[-1].west)
    x = Row(word[::-1]*3, -27)
    windows = [(t, 0, 1) for t in range(20)] + [(19, -2, 3), (20, -2, 3)]
    name, a = sample(x, windows, backend)
    _, b = sample(x, windows, backend, flip=(0, -19))
    assert a[:19] == b[:19] and a[19] != b[19] and a[18] == "0"
    return Report(word, int(word[11]), "".join(a[18:20]), "".join(b[18:20]),
                  tuple(a[20:]), name)


def separated(bits, depth):
    """Companion T-12 board. Each repeated ten-cell group exposes three flags.

    Index 0 is the isolated zero, 4 the large zero block, 5 and 6
    the pair. Only the truth table and the selected tape are checked
    here. The full no-reuse layout is in TrackSpoolCrossTape.lean.
    """
    if depth < 0 or not bits:
        raise ValueError("supply a nonempty word and a nonnegative depth")
    r = 3
    n = 1 << (2*depth+1)
    stock = "".join(lane(b, r) for b in binary(bits))
    previous = back(stock, 12)
    pitch = 75+20*r
    marks, tape = [], []
    for i in range(len(bits)):
        j = i*pitch + 40 + 10*r
        p, q = previous[j], previous[j+2]
        panel = previous[j+35:j+45]
        assert previous[j+35:(i+1)*pitch] == panel*r
        flags = panel[0], panel[4], panel[5]
        marks.append((p, q, *flags))
        if flags[0] == "1":
            tape.append(X[0])
        if flags[1] == "1":
            tape.append(X[0]*n)
        if flags[2] == "1":
            tape.append((X[0]+X[1])*(2*n))
    observed = "".join(tape), 4*int(marks[-1][1])
    raw = "".join((X[0]+X[int(b)])*(1 << depth) for b in bits)
    state = raw, 4
    for _ in range(2*depth+4):
        state = epoch(*state)
    assert observed == state
    return marks, observed


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--cross", type=int, help="also check the separated board at this depth")
    args = parser.parse_args()
    out = last_cone(args.bits, args.backend, literal=args.literal)
    print(out.backend, "panel", out.panel, "parity", out.parity)
    print("Site zero", out.ordinary, "after diagnostic edit", out.changed)
    print("Sites -2 through 0", *out.spatial)
    if args.cross is not None:
        rows, (tape, phase) = separated(args.bits, args.cross)
        print("Separated board, incoming/outgoing/single/zeros/pairs")
        for b, marks in zip(args.bits, rows):
            print(b, *marks)
        print("After the first dependent turn", len(tape), "bits, phase", phase)
