"""A fixed periodic B75 station with a generated multi-gate transfer."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.pulse_gap.double_relay_bobbin_track_pulse_gap import Visit, experiment, visits
from research.general.rule30.rule30 import Row, binary


# Number of columns before the repeated pair, then a spatial period.
WIDTHS = {18: (40, 1962), 20: (1500, 155)}


def columns(span=18):
    """Initial bits outwards from zero, split at the certified repeat."""
    if span not in WIDTHS:
        raise ValueError("span must be 18 or 20")
    seam, period = WIDTHS[span]
    u, v = (1 << span)-258, 0
    bits = []
    for j in range(seam+period):
        if j == seam:
            anchor = u, v
        bits.append(str(u & 1))
        turn = (u >> 1) | ((u & 1) << (span-1))
        u, v = turn ^ (u | v), u
    if (u, v) != anchor:
        raise AssertionError("western columns did not close")
    return "".join(bits[:seam]), "".join(bits[seam:])


def install(payload, *, span=18, right="0"):
    """Payload begins at physical site 3."""
    seam, repeat = columns(span)
    return Row(seam[::-1] + "01" + binary(payload), 1-len(seam), repeat, right)


def board(a, right="0"):
    if a not in (0, 1):
        raise ValueError("a must be a bit")
    payload = f"{(281350 + 8*a) >> 2:044b}"[::-1]
    return install(payload, right=right)


def decode(column):
    """Three reads relative to the initial contact at tick zero."""
    b = int(column[3])
    c = int(column[21])
    mismatch = int(column[26]) if c else 1-int(column[44])
    return b ^ mismatch, b, c


@dataclass(frozen=True)
class Replay:
    reports: tuple[Visit, ...]
    generated: tuple[int, ...]
    decoded: tuple[int, int, int]


def replay(a, *, n=6, b=None, c=None, right="0"):
    """Overwrite the first and/or second gate only when requested."""
    if n < 3:
        raise ValueError("the replay needs at least three visits")
    changes = {j: v for j, v in enumerate((b, c)) if v is not None}
    col, _, gates = experiment(board(a, right), 18*(n-1)+10, changes)
    reports = tuple(visits(col))
    generated = tuple(z for _, z, _ in gates)
    if b is None:
        b = a
    if c is None:
        c = 1-b
    state = decode(col)
    if state != (a, b, c) or generated[:3] != (a, 1-b, 1-c):
        raise AssertionError("single-column result or generated transfer differs")
    if [v.start for v in reports] != list(range(0, n*18, 18)):
        raise AssertionError("misaligned or missing markers")
    return Replay(reports, generated, state)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, choices=[0, 1], nargs="?", default=0)
    p.add_argument("--b", type=int, choices=[0, 1])
    p.add_argument("--c", type=int, choices=[0, 1])
    p.add_argument("-n", type=int, default=6)
    p.add_argument("--right", default="0")
    args = p.parse_args()
    print(replay(args.a, n=args.n, b=args.b, c=args.c, right=args.right))


if __name__ == "__main__":
    main()
