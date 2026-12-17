"""Single-register timing from the surviving half-speed return.

Every occupied lane emits a fast and a slow echo. At an intersection
the fast one erases the slow one. The actual controller in
TrackLyricWestProbeFerryCM listens after the old completion date.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from random import Random

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.console.track_lyric_console import Line, clear
from research.track_lyric.echo.track_lyric_echo import echoes, listen
from research.track_lyric.station.track_lyric_probe import Book, survey
from research.track_lyric.station.track_lyric_station import calibrate
from research.track_lyric.sync.track_lyric_sync import initial, measure
from research.track_lyric.west.track_lyric_west import width


class Ferry(Line):
    """Add two bit planes to the 35-bit circuit. Use no stored echo ages."""

    def __init__(self, dirty=0, seed=30):
        super().__init__(dirty, seed)
        rng = Random(71+seed)
        self.live, self.past = (rng.getrandbits(dirty) for _ in range(2))

    def reset(self):
        super().reset()
        self.live &= ~1
        self.past &= ~1

    def step(self, pair=None, final=False):
        old = self.hot
        super().step(pair, final)
        # Line's two instrumentation fields are unused in this circuit.
        self.age = self.last = 0
        born = self.end & (self.a | self.b)
        back = clear(self.past >> 1, old | self.hot | self.occ)
        self.past = clear(self.live, self.hot)
        self.live = born | back

    def visit(self, fresh):
        if not fresh:
            raise ValueError("empty capture")
        self.reset()
        for remaining, pair in zip(range(len(fresh), 0, -1), fresh):
            self.step(pair, remaining == 1)
        age = 0
        ready = False
        while True:
            if self.done & 1 and self.reference == self.sampled:
                return Result(age, True)
            if ready and self.live & 1:
                return Result(age, False)
            ready |= bool(self.done & 1)
            self.step()
            age += 1
            if age > 3*len(fresh):
                raise ValueError("no surviving late echo on this input")


@dataclass(frozen=True)
class Result:
    age: int
    alarm: bool


def continuous(book, raw, start, wait, line):
    while wait is not None and start+wait < len(raw):
        if wait < 3:
            raise ValueError("missing cue")
        size = 3 << ((wait // 3).bit_length()-1)
        for _ in range(wait-size):
            line.step()
        end = start+wait
        fresh = raw[end-size+1:end+1]
        event = line.visit(fresh)
        yield end, size, event
        if event.alarm:
            break
        delay = measure(book, event.age // 3).wait
        if delay is None or delay < event.age:
            raise ValueError("no safe delay")
        start, wait = end+event.age, delay-event.age


def replay(program, word, through, backend="auto", dirty=37):
    book = Book.make(program)
    upper = through // (12*book.period)
    if (not word.startswith("1") or not upper
            or book.period*(body(word)+1)+1 > through):
        raise ValueError("need a leading high and a longer horizon")
    controls = calibrate(program, width(upper), limit=through)
    row = encode(program, word, backend)
    method, raw = sample(row, [(t, 0, 2) for t in range(through+1)], backend)
    count = survey(controls, raw)
    answers = list(continuous(book, raw, *initial(book, count), Ferry(dirty)))
    states = program.states(word, len(answers))
    next(states)
    for end, size, result in answers:
        _, tape = next(states)
        expected = listen(echoes(raw[end-size+1:end+1]))
        delay = expected.lag if expected.alarm else 3*(expected.last//2)
        if (delay != result.age or expected.last != end-row.start
                or expected.alarm != result.alarm or result.alarm != (not tape)):
            raise AssertionError((end, size, result, tape))
    return method, answers


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="1")
    ap.add_argument("--word", default="1")
    ap.add_argument("--through", type=int, default=290368)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--dirty", type=int, default=37)
    args = ap.parse_args()
    method, answers = replay(Program(tuple(args.rules.split(","))),
                             args.word, args.through, args.backend, args.dirty)
    print(method, "single-register feedback")
    for end, size, event in answers:
        print(f"pairs {end-size+1}..{end}  "
              f"age {event.age}  at {end+event.age}  alarm {int(event.alarm)}")


if __name__ == "__main__":
    main()
