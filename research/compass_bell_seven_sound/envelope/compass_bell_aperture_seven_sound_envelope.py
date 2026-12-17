"""Check paired calibration and the command containing the 13-tick break.

This checks the tag states, launch arithmetic and available time. The
physical claim for the full Rule 30 trajectory is the Lean theorem.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import date
from research.compass_queue.overview.compass_queue import body, launch
from research.general.rule30.rule30 import Program
from research.general.sparse_tag.sparse_tag import PROGRAM, U
from research.watch_head_canal.tide.watch_head_canal_tide import batch, raw


def extend(program, mark):
    if not 0 <= mark < len(program.rules):
        raise ValueError("mark outside table")
    return Program(program.rules[:mark]+(U,)+program.rules[mark+1:])


def calibration(positive, negative, index):
    """Order of the initial ranks and a stride for the selected tap."""
    if len(positive) >= index or positive == negative:
        raise ValueError("expected distinct inputs and a late command")
    high, low = launch(0, positive), launch(0, negative)
    gap = abs(high-low)
    scale = 1 << (3*index+1)
    stride, odd = scale // (gap & -gap), gap // (gap & -gap)
    if not stride or odd % 2 != 1 or stride*gap != odd*scale:
        raise AssertionError("gap calibration")
    return low < high, stride, odd


class Window(NamedTuple):
    index: int
    tape: str
    period: int
    start: int
    first: int
    last_checked: int
    end: int


def check(program, mark, positive, negative, index):
    """A finite check. Infinite negative activity is a separate proof."""
    calibration(positive, negative, index)
    table = extend(program, mark)
    period = 1 << len("".join(table.rules))
    for w in (positive, negative):
        before = list(program.states(w, index))
        after = list(table.states(w, index+1))
        if before != after[:index+1] or len(before) < index+1 or not before[-1][1]:
            raise AssertionError("early halt or modified premark history")
        marks = [i for i, (q, tape) in enumerate(before)
                 if q == mark and tape.startswith("1")]
        if marks != ([index] if w == positive else []):
            raise AssertionError("wrong marked command")
        if w == positive:
            start = period*(launch(3*index, before[-1][1])-launch(0, w))
            end = period*(launch(3*index+3, after[-1][1])-launch(0, w))
            first, last = date(start), date(start, start)
            if (body(U) < 4096 or after[-1][1] != before[-1][1][1:]+U
                    or not start < first <= last < end):
                raise AssertionError("outside marked interval")
            window = Window(index, before[-1][1], period, start, first, last, end)
    return window


def tide(prefix, depth):
    for _, d, index, tape, time, _ in batch(prefix, depth):
        p = prefix+"0"*(4*((1 << depth)-(1 << d)))
        n = (1 << d)-1
        window = check(PROGRAM, 3, raw(p, n, True), raw(p, n, False), index)
        if window.tape != tape or window.start != 128*time:
            raise AssertionError("appointment")
        yield window


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix")
    parser.add_argument("depth", type=int)
    args = parser.parse_args()
    for window in tide(args.prefix, args.depth):
        print("command", window.index, "tape", window.tape,
              "start bits", window.start.bit_length(), "first break bits", window.first.bit_length(),
              "last checked bits", window.last_checked.bit_length(), "end bits", window.end.bit_length())
