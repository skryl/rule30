"""Read a generated eight-phase payload bit into a physical two-slot Rule 30 queue."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import spindle as source
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_reel as reel
from research.track.spool import spindle_watch_fifo as fifo

PLATE = (21, 11, 0x197D48)


class Trace(NamedTuple):
    lane: int
    mark: tuple
    before: str
    epochs: list
    queue: list


def selected(n, ordinal):
    return (2*ordinal+1) << n


def layout(word, payload, steps, delay=0, ordinal=0, mask=reel.open_mask):
    """Move one accepted lane to the west and install the exact finite suffix."""
    if not binary(word) or not binary(payload) or min(ordinal, steps, delay) < 0:
        raise ValueError("use a binary word and payload with nonnegative step, delay and ordinal")
    n = source.depth(len(word))
    lane = selected(n, ordinal)
    if lane >= len(word):
        raise ValueError("select an existing compressed symbol")
    east, size = reel.layout(word[:lane]+"0"+word[lane+1:], payload, mask=mask)
    lane_parts = list(burst.parts(payload, n, lane))
    for c, emit, keep in reel.echo(payload, n, lane, mask):
        lane_parts.extend(reel.operation(c, True, emit, keep))
    period = (fifo.GATES[5],)*delay+fifo.COMPACT
    west = burst.compile_parts((*lane_parts, PLATE, *(period*steps)))
    drive = f"{source.MARK[int(word[lane])]:08b}"[::-1]
    return Row(west+drive+east.data, -len(west)-8), size


def replay(word, payload, steps=6, delay=0, backend="auto", *, ordinal=0, pos=0,
           edit=False, mask=reel.open_mask):
    """Sample the source records, trigger site and FIFO on one unmodified orbit or one trial."""
    if not 0 <= pos < len(payload) or payload[pos] != "1":
        raise ValueError("choose a one in the high-phase payload")
    row, size = layout(word, payload, steps, delay, ordinal, mask)
    count, n = len(word), source.depth(len(word))
    lane = selected(n, ordinal)
    span = burst.span(payload, n)+39*size
    moved = (span+8)*(lane+1)
    windows = []
    for t, p, width in reel.windows(payload, n, count, size):
        index = (p-t)//(span+8)
        windows.append((t, p-moved if index == lane else p, width))
    cut = len(windows)
    time, site = reel.intervention(payload, n, count, size, lane, pos)
    mark = time, site-moved
    t = 14*n+24*(len(payload)+1+size)+11
    j = -8-span-21
    for k in range(steps+1):
        for i in range(1 if k == steps else 1+delay):
            windows.append((t+14*i, j+t-10*i, 15))
        t += 34+14*delay
        j -= 55+24*delay
    engine, raw = sample(row, windows, backend, flip=mark if edit else None)
    stages = [raw[i:i+count+1] for i in range(0, cut, count+1)]
    queue = [fifo.Reading(t, j, s) for (t, j, _), s in zip(windows[cut:], raw[cut:], strict=True)]
    before = stages[2*n+2+2*(pos+1)][lane][6]
    return engine, Trace(lane, mark, before, list(reel.epochs(payload, n, stages)), queue)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="input whose length has odd part 1 mod 4")
    parser.add_argument("payload", help="high-phase program bits")
    parser.add_argument("--ordinal", type=int, default=0, help="address in the compressed tape")
    parser.add_argument("--pos", type=int, default=0, help="chosen one in the program")
    parser.add_argument("--edit", action="store_true", help="flip just the generated mark")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--delay", type=int, default=0)
    engine, trace = replay(**vars(parser.parse_args()))
    print(engine, "lane", trace.lane, "tick", trace.mark[0], "site", trace.mark[1],
          "generated bit", trace.before)
    for epoch, (phase, tape) in enumerate(trace.epochs):
        print(f"epoch {epoch:2} phase {phase}  {tape}")
    print("  tick    site  raw aperture     tape  empty")
    for r in trace.queue:
        print(f"{r.tick:6} {r.site:7}  {r.raw}  {r.tape or 'ε':4}  {int(r.empty)}")
