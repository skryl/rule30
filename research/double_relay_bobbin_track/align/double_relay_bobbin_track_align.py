"""One delivery delay for every literal eight-phase Latch input.

The Walker supplies exact read times. The Trio register replay at those
times is conditional on delivery. No link between the two orbits is assumed
by the date calculation.
"""

from research.compass_queue.overview.compass_queue import body
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import binary
from research.track_chime.trio.track_chime_trio import BLOCK, advance
from research.track.clock_repeat.track_clock_repeat import latch, pulses
from research.track.origin.track_origin import initial
from research.track.signal.track_signal import encode

PERIOD = 35*BLOCK
DELAY = PERIOD-1


def pack(raw):
    """The true delimiter separates the immutable tape and its zero padding."""
    return binary(raw)+"1"+"0"*(11-(len(raw)+1) % 12)


def source(payload, word):
    return initial(latch(payload), pack(encode(word)))


def schedule(payload, word, commands):
    """Return the literal read dates, using the unmodified queue and a longer header."""
    raw = encode(word)
    panel = source(payload, word)
    period = Board(0, panel.data[1:-1]).P
    scale = 1 << (len(pack(raw))+1)
    age = 1+period*(1+body(raw))
    for p in pulses(payload, word, commands):
        yield p.head, age+scale*p.read


def run(payload, word, commands, cycles=lambda _: 0):
    """Yield high command, date including transport, and new Trio register."""
    state = 0
    previous = -1
    for i, (head, tick) in enumerate(schedule(payload, word, commands)):
        if head == "0":
            continue
        k = cycles(i)
        if not isinstance(k, int) or k < 0:
            raise ValueError("extra transport must use whole nonnegative cycles")
        t = tick+DELAY+PERIOD*k
        if t <= previous:
            raise ValueError("high contacts must arrive in order")
        if t % BLOCK:
            raise AssertionError("off-grid read")
        state = advance(state, t % 35)
        yield i, t, state
        previous = t


def main():
    for word in ("00000", "00100", "0", "00"):
        events = list(run("010", word, 440))
        first = next((k for k, (_, _, state) in enumerate(events) if state == 3), None)
        print(word, "literal width", len(source("010", word).data), "delay", DELAY,
              "lock", None if first is None else
              [(i, t % 35, s) for i, t, s in events[first-2:first+1]])


if __name__ == "__main__":
    main()
