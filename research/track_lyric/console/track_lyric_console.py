"""Continuous reuse of the auxiliary line on literal Rule 30 captures.

In a bit plane bit j is lane j. Raw site zero and one feed only lane
zero. Each step uses the previous planes, with a separate reset wave
that never affects the observed orbit. The default fast replay uses
Grid.again to evaluate only the causally clean part of each capture.
--literal also advances every occupied or dirty cell during idle time.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from random import Random

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.echo.track_lyric_echo import Answer, echoes, listen
from research.track_lyric.station.track_lyric_probe import Book, survey
from research.track_lyric.station.track_lyric_station import calibrate
from research.track_lyric.sync.track_lyric_sync import initial, measure
from research.track_lyric.west.track_lyric_west import width


def clear(bits, mask):
    return bits ^ (bits & mask)


@dataclass
class Motor:
    mirror: int
    one: int
    two: int
    out: int
    back: int
    color: int = 0

    def reset(self):
        self.mirror &= ~1
        self.one &= ~1
        self.two &= ~1
        self.out &= ~1
        self.back &= ~1
        self.color = 0

    def step(self, pulse, hit, blocked):
        mirror = self.two << 1 | pulse
        forward = self.out << 1
        returning = clear(self.back >> 1, blocked)
        home = (self.one | returning) & 1
        self.out = clear(forward, mirror) | home
        self.back = (returning & ~1) | (forward & mirror)
        self.two = clear(self.one, hit)
        self.one = clear(self.mirror, hit)
        self.mirror = mirror
        self.color = (self.color + home) % 3


class Line:
    """Grid.tick. Old packet tags and interior colors are never consulted."""

    def __init__(self, dirty=0, seed=30):
        rng = Random(seed)

        def noise():
            return rng.getrandbits(dirty)

        self.hot = noise()
        self.on, self.old_on = noise(), noise()
        self.end, self.a, self.b = (noise() & self.on for _ in range(3))
        self.old_a, self.old_b = (noise() & self.old_on for _ in range(2))
        self.p, self.q, self.u, self.v, self.w = (noise() for _ in range(5))
        self.occ, self.ref, self.done = (noise() for _ in range(3))
        self.first = Motor(*(noise() for _ in range(5)))
        self.second = Motor(*(noise() for _ in range(5)))
        self.reference = self.sampled = 0
        self.age = self.last = 0

    def reset(self):
        """Overwrite lane zero only, leaving the entire interior untouched."""
        self.hot |= 1
        self.p |= 1
        for key in ('on', 'old_on', 'end', 'a', 'b', 'old_a', 'old_b',
                    'q', 'u', 'v', 'w', 'occ', 'ref', 'done'):
            setattr(self, key, getattr(self, key) & ~1)
        self.first.reset()
        self.second.reset()
        self.reference = self.sampled = 0
        self.age = self.last = 0

    def step(self, pair=None, final=False):
        """Update all finite-support sites simultaneously on the half-line."""
        hit = self.hot << 1
        blocked = hit | self.hot
        self.hot = hit
        both = self.on & self.old_on
        on = (both << 1) | int(pair is not None)
        end = ((self.end & both) << 1) | int(final)
        a = ((self.a ^ (self.old_a | self.old_b)) & both) << 1
        b = (self.old_a & both) << 1
        if pair is not None:
            a |= int(pair[0])
            b |= int(pair[1])
        self.old_on = clear(self.on, hit)
        self.old_a = clear(self.a, hit)
        self.old_b = clear(self.b, hit)
        self.on, self.end, self.a, self.b = on, end, a, b
        self.p, self.q, self.u, self.v, self.w = (
            self.w << 1, self.u << 1,
            clear(self.p, hit), clear(self.q, hit), clear(self.v, hit))
        self.occ = (end & (a | b)) | clear(self.occ >> 1, blocked)
        self.ref = (end & self.p) | clear(self.ref >> 1, blocked)
        self.done = clear(end, self.old_on) | clear(self.done >> 1, blocked)
        self.first.step(end & 1, hit, blocked)
        self.second.step(self.ref & 1, hit, blocked)
        self.age = 0 if final else self.age + 1
        if self.ref & 1:
            self.reference = self.first.color
        if self.occ & 1:
            self.sampled = self.second.color
            self.last = self.age
        if self.done & 1:
            return Answer(self.age, self.last, self.reference, self.sampled)
        return None

    def observe(self, fresh):
        if not fresh:
            raise ValueError("empty capture")
        self.reset()
        for i, pair in enumerate(fresh, 1):
            result = self.step(pair, i == len(fresh))
            if result is not None:
                if i != len(fresh):
                    raise AssertionError("early completion")
                return result
        for _ in range(2 * (len(fresh)-1)):
            result = self.step()
            if result is not None:
                return result
        raise AssertionError("missing completion")


def continuous(book, raw, start, wait, line=None):
    """Count the next wait from the actual completion, including echo time."""
    while wait is not None and start + wait < len(raw):
        if wait < 3:
            raise ValueError("no remaining capture cue")
        size = 3 << ((wait // 3).bit_length() - 1)
        end = start + wait
        fresh = raw[end-size+1:end+1]
        if line is not None:
            for _ in range(wait - size):
                line.step()
            answer = line.observe(fresh)
        else:
            answer = listen(echoes(fresh))
        yield end, size, answer
        if answer.alarm:
            break
        delay = measure(book, answer.last // 2).wait
        if delay is None or delay < answer.lag:
            raise ValueError("no safe feedback delay")
        start, wait = end + answer.lag, delay - answer.lag


def replay(program, word, through, backend="auto", line=None):
    book = Book.make(program)
    upper = through // (12 * book.period)
    if (not word.startswith("1") or not upper
            or book.period * (body(word)+1) + 1 > through):
        raise ValueError("need a leading high and a longer horizon")
    controls = calibrate(program, width(upper), limit=through)
    row = encode(program, word, backend)
    method, raw = sample(row, [(t, 0, 2) for t in range(through+1)], backend)
    count = survey(controls, raw)
    answers = list(continuous(book, raw, *initial(book, count), line))

    # Source states and the original raw edge are independent controls.
    states = program.states(word, len(answers))
    next(states)
    for end, size, result in answers:
        _, tape = next(states)
        if (result.last != end-row.start or result.lag != 2*size-2
                or result.alarm != (not tape)):
            raise AssertionError((end, size, result, tape))
    return method, answers


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="1")
    ap.add_argument("--word", default="1")
    ap.add_argument("--through", type=int, default=290368)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--literal", action="store_true")
    ap.add_argument("--dirty", type=int, default=37)
    args = ap.parse_args()
    line = Line(args.dirty) if args.literal else None
    method, results = replay(Program(tuple(args.rules.split(","))),
                             args.word, args.through, args.backend, line)
    print(method, "literal bank" if args.literal else "clean cone")
    for end, size, answer in results:
        print(f"pairs {end-size+1}..{end}  done {end+answer.lag}  "
              f"last +{answer.last}  colors {answer.reference},{answer.sampled}  "
              f"alarm {int(answer.alarm)}")


if __name__ == "__main__":
    main()
