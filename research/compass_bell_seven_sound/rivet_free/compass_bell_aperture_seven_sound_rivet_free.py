"""A fixed western clock. Copy a literal input to the east and observe every tick."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell_seven_sound.rivet_loop.compass_bell_aperture_seven_sound_rivet_loop import WEST, LEFT
from research.general.rule30.rule30 import Row, binary

MUTE = 0x1489664fdff572d92925dfcf089f4771700a8c24bfe
LOUD = 0x1589664fdff572d92925dfcf089f4771700a8c24bfe


def bits(z, length):
    """Sites 2 onward in increasing order. Site 1 is the low, always zero bit."""
    if length < 0 or z < 0 or z & 1 or z.bit_length() > length+1:
        raise ValueError("expected an even word with room for the guard")
    return format(z, f"0{length+1}b")[-2::-1]


def board(word):
    return Row(WEST[::-1] + "0" + binary(word), 1-len(WEST), LEFT)


@dataclass(frozen=True)
class Contact:
    time: int
    a: int
    b: int
    high: int


@dataclass(frozen=True)
class Result:
    contacts: tuple[Contact, ...]
    markers: tuple[int, ...]
    highs: tuple[int, ...]
    missing: int | None
    alarm: int | None
    through: int


def replay(initial, through, flip=None):
    """Use the exact cone. All marker and alert tests are independent of time."""
    if through < 0 or flip is not None and not 0 <= flip[0] <= through:
        raise ValueError("invalid tick")
    lo, hi = -4-through, 3+through
    row = int("".join(str(initial[i]) for i in range(hi, lo-1, -1)), 2)
    history = deque(maxlen=6)
    markers, highs, contacts = [], [], []
    alarm = missing = None
    for t in range(through+1):
        if flip is not None and flip[0] == t and lo <= flip[1] <= hi:
            row ^= 1 << (flip[1]-lo)
        z = row >> (-4-lo)
        history.append((t, z >> 5 & 1, z >> 7 & 1))
        if z & 7 == 0 and len(history) == 6:
            contacts.append(Contact(*history[0], z >> 4 & 1))
        if z & 15 in (0, 1, 8):
            markers.append(t)
            if z & 16:
                highs.append(t)
            elif missing is None:
                missing = t
        if z & 0b10110 == 0:
            alarm = t
            break
        row = (row << 1) ^ (row | (row >> 1))
    return Result(tuple(contacts), tuple(markers), tuple(highs), missing, alarm, t)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="literal bits in increasing site order, or 'loud' or 'mute'")
    parser.add_argument("--through", type=int, default=700)
    parser.add_argument("--flip", type=int, nargs=2, metavar=("TICK", "SITE"))
    args = parser.parse_args()
    word = {"loud": bits(LOUD, 168), "mute": bits(MUTE, 168)}.get(args.word, args.word)
    result = replay(board(word), args.through, args.flip)
    print("literal", word)
    for c in result.contacts:
        print(f"t={c.time} pair={c.a}{c.b} t={c.time+5} high={c.high}")
    print("markers", len(result.markers), "highs", len(result.highs),
          "missing", result.missing, "alarm", result.alarm, "through", result.through)
