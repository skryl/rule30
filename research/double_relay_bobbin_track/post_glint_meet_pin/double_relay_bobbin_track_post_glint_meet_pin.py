"""Opposite flights from the two live letters in Track.Nineteen.

The carrier is prepared on the 01 control once per width. The source
and the physical row are evolved independently.
"""
import argparse
from dataclasses import dataclass

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay as track
from research.flare.pin.flare_pin import place, prepare
from research.flare.track_coincide_early.flare_track_coincide_early import PAYLOAD, fields
from research.general.rule30.rule30 import Row


def geometry(q):
    """Return the NOR time and site."""
    if q <= 0 or q & (q - 1):
        raise ValueError("expected a positive power of two")
    return 2 * q + 2, 208 * q - 24


def install(word):
    a, b = fields(word)
    q = len(word) // 9
    t, p = geometry(q)
    # The inactive 01 reference always has eastern word 2.
    template = prepare(2, t)
    delta = p - place(t)
    assert delta % 143 == 0
    stock = template.data[:-2]
    east = 2 + 4 * a + ((1 - b) << (2 * t - 2))
    digits = "".join(str((east >> i) & 1) for i in range(2 * t - 1))
    assert template.start + delta + len(stock) == p - t
    return Row(stock + digits, template.start + delta, template.left)


@dataclass(frozen=True)
class History:
    flights: tuple
    equality: int
    output: int
    double_zero: int | None
    echoes: tuple


def run(row, q, through, flip=False, *, edit_at=None):
    """Literal packed Rule 30, cropping one cell from either side per tick."""
    t, p = geometry(q)
    if through < p + t:
        raise ValueError("the horizon must cover the full contact cone")
    if edit_at is not None and (flip or edit_at < 0 or edit_at % 2 or edit_at >= t - 2):
        raise ValueError("choose either a collision flip or an even in-flight edit")
    x = sum(row[j] << (j + through - 1) for j in range(1 - through, 3 + through))
    both = []
    flights = []
    echo = []
    alarm = None
    for s in range(through + 1):
        offset = through - 1 - s
        if s == edit_at:
            x ^= 1 << (offset + p - t + 2 + s)
        if s < t - 2:
            flights.append(((x >> (offset + p - t + 2 + s)) & 1,
                            (x >> (offset + p + t - 2 - s)) & 1))
        if s == t - 2:
            equality = (x >> (offset + p)) & 1
        if s == t:
            output = (x >> (offset + p)) & 1
            if flip:
                x ^= 1 << (offset + p)
        pair = (x >> (offset + 1)) & 3
        if both and not (pair & 2 or both[-1] & 2) and alarm is None:
            alarm = s
        if s >= 11 and pair != both[-11]:
            echo.append(s)
        both.append(pair)
        x ^= (x >> 1) | (x >> 2)
    return History(tuple(flights), equality, output, alarm, tuple(echo))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="000000000")
    parser.add_argument("--extra", type=int, default=300)
    args = parser.parse_args()
    w = args.word
    row = install(w)
    q = len(w) // 9
    t, p = geometry(q)
    through = 418 * q - 49 + args.extra
    source = track(PAYLOAD, w, through)
    plain = run(row, q, through)
    changed = run(row, q, through, True)
    print("source empty through", through, source.empty)
    print("operands", p - t + 2, p + t - 2)
    print("collision time and site", t - 2, p)
    print("NOR time and site", t, p)
    print("equality and NOR", plain.equality, plain.output)
    print("first 00", plain.double_zero, "after flip", changed.double_zero)
    print("first five echo completions", plain.echoes[:5])
    print("first 00 after last in-flight edit", run(row, q, through, edit_at=t - 4).double_zero)


if __name__ == "__main__":
    main()
