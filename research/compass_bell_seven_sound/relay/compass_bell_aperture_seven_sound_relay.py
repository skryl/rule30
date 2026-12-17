"""Run a generated Queue mark, a parity stream and a local oscillator.

All three stages share a single packed Rule 30 cone starting at tick zero.
An optional diagnostic changes just one cell on one tick of a separate run.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL, fuel
from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import TWO, step
from research.compass.four_signed.compass_four_signed import inverse
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import binary
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


class Rig(NamedTuple):
    width: int
    release: int
    error: int
    contact: int
    letters: tuple
    gate: int


def geometry(k):
    if k < 1:
        raise ValueError("at least one literal is required")
    n = k-1
    return Rig(13281+8085*n, 319+195*n, 42431+25350*n, 13462+8085*n,
               tuple((274+195*j, 13418+8085*n-90*j) for j in range(k)),
               13399+7995*n)


def stream(v):
    if not binary(v):
        raise ValueError("empty control word")
    return (0, 0)+tuple(int(d) for d in "0000".join(v))


def sender(bit):
    """The original Sound upper preparation after two extra strobes."""
    roof = _evolve(fuel(bit) >> 51, 8)
    if roof != (0xa111 if bit else 0xa1d8):
        raise AssertionError("bad Queue header")
    if bit and _evolve(roof, 196) ^ _evolve(roof, 132) != 1:
        raise AssertionError("not the generated rightmost difference")
    return roof


@lru_cache(maxsize=8)
def patch(bit, v, backend="auto"):
    """Compile the exact finite interval at sites 1 through rig.width."""
    rig = geometry(len(v))
    upper = sender(bit)
    pins = stream(v)
    high = 0
    for c in pins:
        for op in SLOTS[c]:
            high = _evolve((high << 19) | op, 13)
    high = _evolve((high << 8) | 80, 6)
    width = 57*len(pins)+8
    base = rig.gate-33
    wall = "".join(str((COLUMNS[i % 533] >> 6) & 1)
                   for i in reversed(range(base-rig.release)))
    plate = wall+f"{PLATE:032b}"[::-1]+f"{high:0{width}b}"[::-1]
    control = inverse(rig.release-196, plate, backend)
    # The first seven cells of the packet are fixed. Everything from
    # cell eight eastwards is left to the original moving sender.
    register = f"{PACKETS[3]:07b}"[::-1]
    final = control+register+f"{_evolve(upper, 196):016b}"[::-1]
    data = inverse(196, final, backend)
    if len(data) != rig.width or int(data[-16:][::-1], 2) != upper:
        raise AssertionError("wrong source extent or sender")
    return int(data[::-1], 2)


def install(bit, v, backend="auto"):
    rig = geometry(len(v))
    origin = rig.error+131
    medium = "".join(str(x & 1) for x in COLUMNS)
    west = int((medium*(origin//533+1))[:origin+1], 2)
    return west | (patch(bit, v, backend) << (origin+1)), origin, rig


def launch(bit, v, t):
    """Packed row at time t, with the same coordinate origin at a fixed length."""
    row, _, _ = install(bit, v)
    for _ in range(t):
        row = step(row)
    return row


class Report(NamedTuple):
    contact: int
    controls: str
    output: int
    phase_error: int | None
    pair: int | None
    double_low: int | None


def replay(bit, v, edit=None, backend="auto"):
    """Use -2 one tick before the mark, -1 at the mark, or a zero-based literal index."""
    row, origin, rig = install(bit, v, backend)
    if edit is not None and not -2 <= edit < len(v):
        raise ValueError("invalid edit index")
    flip = None
    if edit is not None:
        if edit == -2:
            flip = 195, rig.contact-1
        elif edit == -1:
            flip = 196, rig.contact
        else:
            flip = rig.letters[edit]
    sites = dict(rig.letters)
    controls = ""
    phase_error = pair = double_low = previous = None
    for t in range(rig.error+99):
        if flip is not None and flip[0] == t:
            row ^= 1 << (origin+flip[1])
        if t == 196:
            contact = (row >> (origin+rig.contact)) & 1
        if t in sites:
            controls += str((row >> (origin+sites[t])) & 1)
        if t == rig.release:
            output = (row >> (origin+rig.gate)) & 1
        if phase_error is None:
            face = (row >> (origin-3)) & 15
            if face != NORMAL[t % 13]:
                if face != BREAK:
                    raise AssertionError(("wrong first phase error", t, face))
                phase_error = t
        low = (row >> (origin-32)) & 3
        if pair is None and low == 0:
            pair = t
        if double_low is None and previous == 0 and low < 2:
            double_low = t
        if double_low is None and low >> 1 != (TWO >> (t % 13)) & 1:
            raise AssertionError(("wrong pulse", t))
        previous = low >> 1
        row = step(row)
    b = bit ^ int(edit in (-1, -2))
    w = "".join(str(int(c) ^ (i == edit)) for i, c in enumerate(v))
    hit = b and w.count("1") % 2
    expected = (rig.error, rig.error+98, rig.error+98) if hit else (None,)*3
    result = Report(contact, controls, output, phase_error, pair, double_low)
    if result != Report(b, w, hit, *expected):
        raise AssertionError(result)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=[0, 1])
    parser.add_argument("controls")
    parser.add_argument("--edit", type=int, help="-2 one tick before the generated head, -1 at it, 0 for the first literal")
    parser.add_argument("--backend", choices=("auto", "python"), default="auto")
    args = parser.parse_args()
    print(geometry(len(args.controls)))
    print(replay(args.bit, args.controls, args.edit, args.backend))
