"""A single repeated Rule 30 comparator. Observe 010 on sites 0 through 2."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.clash.compass_bell_aperture_seven_sound_clash import source
from research.compass_bell_seven_sound.rivet.compass_bell_aperture_seven_sound_rivet import Contact, DRIVE
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import SAFE

STEM, PERIOD = 4047, 2444


def western():
    """One fixed row. Temporal words are stored with their first bit low."""
    c, r = DRIVE[1], 1 << 24
    data = []
    for _ in range(STEM + PERIOD):
        data.append((c, r))
        c, r = ((c >> 1) | ((c & 1) << 25)) ^ (c | r), c
    if data[STEM] != (c, r) or (c, r) != (0x1800284, 0x2fff8f7):
        raise ValueError("wrong western period")
    bits = "".join(str(c & 1) for c, _ in data)
    return bits[:STEM], bits[STEM:]


WEST, LEFT = western()


def board(mask, seam=36, suffix=""):
    """One flip at -25-26j for each 1 in mask, j indexed from zero."""
    if seam not in SAFE:
        raise ValueError("unverified seam")
    bits = list(WEST + LEFT*(len(binary(mask))//94))
    for j, b in enumerate(mask):
        if b == "1":
            p = 25+26*j
            bits[p] = str(1-int(bits[p]))
    data = "".join(reversed(bits)) + f"{seam:011b}"[::-1] + binary(suffix)
    return Row(data, 1-len(bits), LEFT)


def requests(walk):
    """The high population must be all ones. Read the low population by digits."""
    m, n = binary(walk).count("1"), walk.count("0")
    if m & (m+1) or n > m:
        raise ValueError("need 2^k-1 up steps and fewer than 2^k down steps")
    return "".join(str(1-(n >> j & 1)) for j in range(m.bit_length()))


def install(walk):
    return board(requests(walk))


@dataclass(frozen=True)
class Result:
    contacts: tuple[Contact, ...]
    alarm: int | None
    missing: int | None
    markers: tuple[int, ...]
    highs: tuple[int, ...]
    through: int


def replay(initial, through, flip=None):
    """An optional separate edit at a (time, site). No source or mask is read."""
    if through < 0 or flip is not None and not 0 <= flip[0] <= through:
        raise ValueError("invalid tick")
    low = -2-through
    row = int("".join(str(initial[i]) for i in range(through+3, low-1, -1)), 2)
    markers, highs, contacts = [], [], []
    alarm = missing = None
    for t in range(through+1):
        if flip is not None and flip[0] == t and low <= flip[1] <= through+3:
            row ^= 1 << (flip[1]-low)
        z = row >> (-2-low)
        east = z >> 3 & 7
        if east == 5 or (east == 2 and z & 3 == 0):
            markers.append(t)
            if z & 4:
                highs.append(t)
            elif missing is None:
                missing = t
        if t % 26 == 24:
            pins = tuple(z >> i & 1 for i in (1, 2, 3))
        elif t % 26 == 25:
            contacts.append(Contact(t-1, *pins, z >> 2 & 1))
        if z >> 2 & 7 == 2:
            alarm = t
            break
        row = (row << 1) ^ (row | (row >> 1))
    return Result(tuple(contacts), alarm, missing, tuple(markers), tuple(highs), t)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="a signed walk, or a request mask with --mask")
    parser.add_argument("--mask", action="store_true")
    parser.add_argument("--through", type=int, default=300)
    parser.add_argument("--passes", type=int, default=5, help="source check only")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("TICK", "SITE"))
    args = parser.parse_args()
    initial = board(args.word) if args.mask else install(args.word)
    seen = replay(initial, args.through, args.flip)
    print(f"patch {len(initial.data)} cells starting at {initial.start}")
    for contact in seen.contacts:
        print(contact)
    print(f"first 010={seen.alarm} first missed high={seen.missing} "
          f"markers={len(seen.markers)} through={seen.through}")
    if not args.mask:
        lengths, passed, command = source(args.word, args.passes)
        print(f"source lengths={lengths} first marked pass={passed} command={command}")
