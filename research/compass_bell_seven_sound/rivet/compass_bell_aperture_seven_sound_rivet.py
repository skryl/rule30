"""Rivet. Western installation, recurrent raw Rule 30 comparison.

Observe sites -3..0 every tick. The optional seven-site pulse and operand
readings have no influence on the dynamics or on detection of 0010.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.clash.compass_bell_aperture_seven_sound_clash import source
from research.compass_bell.crest_rise.compass_bell_crest_rise import seed, tests
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, SAFE, WALL

DRIVE = (0x27ad3d6, 0x266bffe)  # chronological order, low bit first
PULSES = ("0110001", "1101001", "1111000")
GATE = frozenset(int(w[::-1], 2) for w in PULSES)


def controls(pairs):
    """Separate coordinate streams. The B input is used only on tick 24."""
    left = right = 0
    for i, (a, b) in enumerate(pairs):
        if a not in (0, 1) or b not in (0, 1):
            raise ValueError("expected bit pairs")
        left |= DRIVE[a] << (26*i)
        right |= b << (26*i+24)
    return left, right


def west(pairs):
    """Pack all prescribed times in a column and recover one column at a time."""
    n = 26 * len(pairs)
    if not n:
        return WALL[::-1]
    c, r = controls(pairs)
    cells = []
    for j in range(533*(2*len(pairs)+1)):
        cells.append(str(c & 1))
        end = COLUMNS[j % 533] & 1  # time n, phase zero
        c, r = ((c >> 1) | (end << (n-1))) ^ (c | r), c
    return "".join(reversed(cells))


def board(pairs, archive="", seam=36, suffix=""):
    """Low site first. All bits after the seam are unconstrained."""
    if seam not in SAFE:
        raise ValueError("unverified seam")
    left = west(tuple(pairs))
    right = f"{seam:011b}"[::-1] + binary(archive) + binary(suffix)
    return Row(left + right, 1-len(left), WALL)


def install(walk):
    return board(tests(walk), seed(walk))


@dataclass(frozen=True)
class Contact:
    time: int
    west: int
    center: int
    east: int
    output: int


@dataclass(frozen=True)
class Result:
    contacts: tuple[Contact, ...]
    alarm: int | None
    missing: int | None
    pulses: tuple[int, ...]
    through: int


def replay(initial, through, flip=None):
    """Only the installed row, tick bound, and optional site-5 edit enter here."""
    if through < 0 or flip is not None and not 0 <= flip <= through:
        raise ValueError("invalid tick")
    low = -7-through
    x = sum(initial[i] << (i-low) for i in range(low, through+6))
    pulses, contacts = [], []
    alarm = missing = None
    for t in range(through+1):
        if flip == t:
            x ^= 1 << (5-low)
        z = x >> (-7-low)
        if z & 127 in GATE:
            pulses.append(t)
            if not (z & 128) and missing is None:
                missing = t
        if t % 26 == 24:
            pins = tuple(z >> i & 1 for i in (6, 7, 8))
        elif t % 26 == 25:
            contacts.append(Contact(t-1, *pins, z >> 7 & 1))
        if z >> 4 & 15 == 4:  # 0010 at -3..0
            alarm = t
            break
        x = (x << 1) ^ (x | (x >> 1))
    return Result(tuple(contacts), alarm, missing, tuple(pulses), t)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="signed walk with 1 up, 0 down")
    parser.add_argument("--through", type=int, default=300)
    parser.add_argument("--passes", type=int, default=5, help="source check only")
    parser.add_argument("--flip", type=int, metavar="TICK", help="diagnostic flip of site 5")
    args = parser.parse_args()
    row = install(args.word)
    seen = replay(row, args.through, args.flip)
    print(f"patch {len(row.data)} cells starting at {row.start}")
    for contact in seen.contacts:
        print(contact)
    print(f"first 0010={seen.alarm} first missed high={seen.missing} "
          f"pulses={len(seen.pulses)} through={seen.through}")
    lengths, passed, command = source(args.word, args.passes)
    print(f"source lengths={lengths} first marked pass={passed} command={command}")
