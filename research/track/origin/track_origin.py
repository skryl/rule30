"""An eight-rule input family with no orbit shared up to spacetime shifts.

'initial' writes the input and program literally. 'dates' uses the
external Walker schedule. Only 'prefixes' runs Rule 30 directly.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.clock.track_clock import detect, schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def initial(program, raw):
    return Row("10"+binary(raw)+header(program)+"1")


def prefixes(program, raw, ticks, backend="auto"):
    """Exact physical rows trimmed to their full nonzero support."""
    row = initial(program, raw)
    return sample(row, [(t, -t, len(row.data)+2*t) for t in ticks], backend)


def dates(payload, word, commands):
    if not word:
        raise ValueError("nonempty Latch input required")
    p = latch(payload)
    raw = encode(word)
    scale = Board(0, initial(p, raw).data[1:-1]).P
    offset = scale*(1+body(raw))+1
    for pulse in schedule(p, word, commands):
        yield offset+(pulse.read << (len(raw)+1))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--commands", type=int, default=280)
    ap.add_argument("--backend", default="auto")
    opts = ap.parse_args()
    p, raw = latch(opts.payload), encode(opts.word)
    mode, rows = prefixes(p, raw, (0, 1, 32, 1024), opts.backend)
    print(mode, "physical widths", [len(row) for row in rows])
    print("confirmations on external pulses",
          [j+1 for j in detect(dates(opts.payload, opts.word, opts.commands))])


if __name__ == "__main__":
    main()
