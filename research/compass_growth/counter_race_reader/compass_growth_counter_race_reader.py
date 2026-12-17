"""Online finite reader for the repeated division machine.

decode(p, row) takes the ordinary finite-patch board and program parameter.
consume(p, words) takes only the four raw bits at sites 4, 5, 6, 13.
Neither function receives input amounts, visit times or a stopping bound.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import encode, labels


@dataclass(frozen=True)
class Timer:
    pc: int
    wait: int


@dataclass(frozen=True)
class Event:
    tick: int
    pc: int
    word: int
    next_pc: int
    delay: int


@dataclass(frozen=True)
class Decision:
    pc: int
    tick: int
    events: tuple


def dispatch(p, pc, word):
    """One finite transition. The four sites are packed low bit first."""
    first, down, up_x, reload_x, up_y, bonus, stop, _ = labels(p)
    if pc <= p:
        empty_x, last = word >> 3 & 1, word >> 2 & 1
        if empty_x:
            return (first, 157) if last else (stop, 1)
        return (stop, 1) if last else (min(p, pc+1), 286)
    empty, flag = word >> 1 & 1, word & 1
    if pc == first:
        return (bonus, 12) if empty else (down+1, 11)
    if down <= pc < up_x:
        r = pc-down
        if empty:
            return (stop, 12) if flag else (reload_x, 11*(26-r))
        return (up_x, 1) if r == 12 else (pc+1, 11)
    if pc == up_x:
        return down, 10
    if pc == reload_x:
        return (first, 143) if empty else (up_y, 1)
    if pc == up_y:
        return reload_x, 142
    return pc, 1


def step(p, timer, word):
    if timer.wait:
        return Timer(timer.pc, timer.wait-1)
    pc, delay = dispatch(p, timer.pc, word)
    return Timer(pc, delay-1)


def consume(p, words):
    """The transition reads only the timer, label and current word.

    The tick index and accumulated events are for output only.
    """
    if p < 0:
        raise ValueError("negative program parameter")
    bonus, stop = labels(p)[5:7]
    timer = Timer(0, 289)
    events = []
    for t, word in enumerate(words):
        if not timer.wait and timer.pc in (bonus, stop):
            return Decision(timer.pc, t, tuple(events))
        nxt = step(p, timer, word)
        if not timer.wait:
            events.append(Event(t, timer.pc, word, nxt.pc, nxt.wait+1))
        timer = nxt
    raise ValueError("input ended before the reader parked")


def frames(row):
    """Exact streaming CA. Expose the reader and alarm ports separately.

    At each tick two further wall sites are enough to extend the current
    support one site to the left. To the right the integer is zero-filled.
    """
    left = row.start
    if left > -2 or row.right != "0" or len(row.left) != 143:
        raise ValueError("expected fixed wall on the left and blank on the right")
    if any(int(v) != bit(11+left-i) for i, v in enumerate(row.left)):
        raise ValueError("incorrect exterior phase")
    row_bits = int(row.data[::-1], 2)
    t = 0
    while True:
        ports = row_bits >> (-2-left)
        yield ((ports >> 6) & 7) | ((ports >> 12) & 8), (ports & 15) == 12
        edge = 12+39*t+left
        wider = (row_bits << 2) | bit(edge-2) | (bit(edge-1) << 1)
        row_bits = wider ^ ((wider >> 1) | (wider >> 2))
        left -= 1
        t += 1


def decode(p, row):
    """Check all alarm ticks independently, through the reporting interval."""
    stream = frames(row)

    def words():
        for word, alarm in stream:
            if alarm:
                raise AssertionError("unexpected early alarm")
            yield word

    result = consume(p, words())
    if result.pc == labels(p)[5]:
        return result, None
    for delta in range(1, 34):
        if next(stream)[1]:
            return result, result.tick+delta
    raise AssertionError("no report in the certified delay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    seed = encode(args.p, args.x, args.y)
    seen, first_hit = decode(args.p, seed)
    for e in seen.events:
        if args.trace or e.delay not in (1, 10, 11, 142, 143, 286):
            print(e.tick, "pc", e.pc, "sites 4,5,6,13", f"{e.word:04b}"[::-1],
                  "next", e.next_pc, "delay", e.delay)
    print("parked", seen.pc, "at", seen.tick, "visits", len(seen.events), "first 0011", first_hit)
