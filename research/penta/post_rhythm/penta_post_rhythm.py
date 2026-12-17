"""False alarms from independent western bits on exact Rule 30 light cones.

The two backgrounds come from the quiet examples of Quick Stop and
Rivet Free. This deliberately changes their normally fixed western side.
"""

from argparse import ArgumentParser

from research.compass_bell_seven_sound.rivet_free.compass_bell_aperture_seven_sound_rivet_free import MUTE, bits, board
from research.quick_stop.free.quick_stop_free import encode
from research.general.rule30.rule30 import Row, binary


def insert(bg, site, delay, word):
    """Overwrite only the payload, preserving even infinite tails."""
    binary(word)
    if delay < 0:
        raise ValueError("negative delay")
    lo = min(bg.start, site-delay+1-len(word))
    hi = max(bg.start+len(bg.data), site-delay+1)
    old = "".join(str(bg[z]) for z in range(lo, hi))
    end = site-delay+1-lo
    new = old[:end-len(word)]+word+old[end:]
    a, b = (bg.start-lo) % len(bg.left), (hi-bg.start-len(bg.data)) % len(bg.right)
    return Row(new, lo, bg.left[a:]+bg.left[:a], bg.right[b:]+bg.right[:b])


def interval(row, site, size, start, height):
    frames = row.cone(site+1-size, site, start+height)
    return tuple("".join(map(str, line)) for d, line in enumerate(frames) if d >= start)


def copy(bg, site, delay, base, height):
    """Set the window base from east to west. Keep one spare high."""
    if len(binary(base)) <= 2*height or height < 0:
        raise ValueError("window base too short")
    known = ""
    for need in reversed(base):
        trial = insert(bg, site, delay, "0"+known)
        z = site+height-len(known)
        got, = interval(trial, z, 1, delay+height, 0)
        known = str(int(need != got))+known
    word = "1"+known
    x = insert(bg, site, delay, word)
    size = len(base)-2*height
    actual = interval(x, site, size, delay+height, height)
    expected = interval(Row(base, 1-size-height), 0, size, 0, height)
    if actual != expected:
        raise AssertionError((word, actual, expected))
    return word, actual


def examples():
    return (("Quick Stop", encode(""), 3, 11, 65),
            ("Rivet Free", board(bits(MUTE, 168)), 0, 26, 64))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--base", default="00000010")
    ap.add_argument("--height", type=int, default=2)
    args = ap.parse_args()
    for name, bg, i, p, d in examples():
        before = interval(bg, i, 1, 0, d)
        if before[p:] != before[:-p]:
            raise AssertionError("bad reference segment")
        false = "1"+str(1-bg[i-d])
        impostor = interval(insert(bg, i, d, false), i, 1, 0, d)
        if before[:-1] != impostor[:-1] or before[-1] == impostor[-1]:
            raise AssertionError("unexpected first difference")
        word, sample = copy(bg, i, d, args.base, args.height)
        print(name, "site", i, "period", p)
        print("  word", false, "breaks at", d, "from", before[-1], "to", impostor[-1])
        print("  word", word, "copies", *sample, "from tick", d+args.height)


if __name__ == "__main__":
    main()
