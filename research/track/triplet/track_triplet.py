"""Recognize the repeating Latch halt rhythm from consecutive high dates.

Queue's external observer selects the high samples. The finite receiver
requires no command indices, payload, or low samples.
"""
from argparse import ArgumentParser

from research.track_chime.overview.track_chime import delay
from research.track.clock_repeat.track_clock_repeat import pulses


def step(state, phase):
    """Return the next match length and whether this high completes a lock."""
    if phase == 26:
        return 1, state == 2
    if phase == 23 and state == 1:
        return 2, False
    return 0, False


def reports(dates, *, offset=None):
    """Yield positions of matching third highs. Positions are zero-based.

    Without offset, time two gaps between highs. With an offset, add the
    known initial correction to each raw date and use absolute phases.
    """
    previous = None
    state = 0
    for i, t in enumerate(dates):
        if t < 0 or previous is not None and t <= previous:
            raise ValueError("expected strictly increasing nonnegative dates")
        if offset is None:
            gap = None if previous is None else (t - previous) % 35
            match = state == 1 and gap == 3
            state = int(gap == 32)
        else:
            state, match = step(state, (t + offset) % 35)
        if match:
            yield i
        previous = t


def highs(payload, word, commands=320):
    """Exact Walker dates from an external replay, including the command limit."""
    for i, event in enumerate(pulses(payload, word, commands)):
        if event.head == "1":
            yield i, event.read


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--commands", type=int, default=320)
    ap.add_argument("--start", type=int, default=0, help="skip this many commands")
    args = ap.parse_args()
    if args.start < 0:
        ap.error("start must be nonnegative")
    events = [(j, t) for j, t in highs(args.payload, args.word, args.commands)
              if j >= args.start]
    correction = delay(args.word)
    for label, offset in (("Gap", None), ("Phase", correction)):
        found = [events[i][0] for i in reports((t for _, t in events), offset=offset)]
        print(f"{label} detector reports on commands {found}")


if __name__ == "__main__":
    main()
