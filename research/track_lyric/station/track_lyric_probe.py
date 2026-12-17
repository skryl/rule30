"""Stationary, fresh two-column measurements on a raw ordinary Queue orbit.

The pilot learns N at site zero. Every later command consumes a disjoint
new interval of site 0,1 pairs and replies with the sole next delay or an
empty-tape signal. The replay uses small ordinary tables that fit the raw
test horizon. The universal eight-rule check is algebraic only.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice

from research.compass_queue.overview.compass_queue import body, encode, header
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_station import calibrate, read
from research.track_lyric.west.track_lyric_west import width
from research.track.signal.track_signal import encode as weave, table


def edge(pairs):
    """Return Probe.prepare.high by scanning temporal columns west.

    Low bits are earlier. At distance d the two most recent remaining
    bits are the record pair at depth d. Lower bits advance one position
    west by inverting the local truth table, using these columns alone.
    """
    if not pairs or any(z not in ("00", "01", "10", "11") for z in pairs):
        raise ValueError("need a nonempty word of binary pairs")
    a, b = (int("".join(z[j] for z in reversed(pairs)), 2) for j in (0, 1))
    top = 0
    last = 1 << (len(pairs)-1)
    for d in range(len(pairs)):
        if (a | b) & last:
            top = d
        mask = last-1
        a, b = ((a >> 1) ^ (a | b)) & mask, a & mask
        last >>= 1
    return top


def mark(top):
    """At an expiration, read three bits from the first zero in the depth."""
    prefix = bin(top)[2:].lstrip("1")
    if prefix[:3] not in ("000", "001"):
        raise ValueError("missing leading depth pattern")
    return prefix[:3] == "001"


def up(x):
    return 1 << max(x.bit_length(), 1)


def peel(x):
    r = up(x)-x
    return up(r)-r


def shift(k, n):
    return ((1 << k)-1) << (3*(n+1))


def command(h):
    """Read the first odd octal digit of h-1 and one more bit."""
    key = (h-1) & (((1 << (3*width(h)))-1)//7)
    if not key:
        raise ValueError("missing queue digit")
    k = ((key-1) ^ key).bit_length() // 3
    digit = ((h-1) >> (3*k)) & 15
    value = {1: None, 5: 0, 7: 1, 9: 0, 13: 1}
    if digit not in value:
        raise ValueError("invalid measured digit")
    return k, value[digit]


@dataclass(frozen=True)
class Book:
    period: int
    entries: tuple

    @classmethod
    def make(cls, program):
        return cls(Board(0, header(program)).P, tuple(
            (len(z), body(z)) for z in program.rules))


def duration(book, h):
    k, bit = command(h)
    if bit is None:
        return None
    n = width(h)
    size, amount = book.entries[k % len(book.entries)] if bit else (0, 0)
    gap = ((1 if bit else 3) << (3*k)) + (amount << (3*n))
    return book.period*(gap + shift(k+1, n+size)-shift(k, n))


@dataclass(frozen=True)
class Result:
    top: int
    rank: int
    wait: int | None


def reply(book, pairs):
    """Read only the fresh word. Absolute time and earlier calls are absent."""
    top = edge(pairs)
    h = peel((2*top-2)//book.period)
    wait = duration(book, h)
    if mark(top) != (wait is None):
        raise AssertionError("depth and decoded reply disagree")
    return Result(top, h, wait)


def survey(controls, samples):
    """Ignore writes, returning only the first apparent empty index."""
    q = 0
    for k, taps in enumerate(controls.taps):
        bits = tuple(int(samples[e.date][0]) for e in taps)
        low, end = read(taps, k, q, bits)
        if end:
            return k
        q += (1+2*low) << (3*k)
    raise ValueError("length survey exceeds horizon")


def visits(book, pairs, count):
    """Raw samples begin immediately after tick 32*P*8**count.

    The example installations, like the complete compilers, start high.
    The first appendant is read from the fixed table.
    """
    size, amount = book.entries[0]
    wait = book.period*(1+(amount << (3*count)) + shift(1, count+size)
                        - (32 << (3*count)))
    del size, amount, count
    pairs = iter(pairs)
    while wait is not None:
        if wait <= 0:
            raise ValueError("first write too short for a fresh observation")
        window = list(islice(pairs, wait))
        if len(window) != wait:
            return
        result = reply(book, window)
        yield wait, result
        wait = result.wait
        del window, result


def replay(program, word, through, backend="auto"):
    """Sample the literal stationary pair at every tick, then validate."""
    book = Book.make(program)
    size = through//(32*book.period)
    if not word.startswith("1") or size < 1:
        raise ValueError("need a leading high and a longer horizon")
    controls = calibrate(program, width(size), limit=through)
    if book.period*(body(word)+1)+1 > through:
        raise ValueError("initial row exceeds test horizon")
    row = encode(program, word, backend)
    method, samples = sample(row, [(t, 0, 2) for t in range(through+1)], backend)
    count = survey(controls, samples)
    start = (32*book.period) << (3*count)
    results = list(visits(book, samples[start+1:], count))
    # Only the following independent check needs the original word.
    if count != len(word):
        raise AssertionError("wrong raw survey result")
    t, answers = start, []
    states = program.states(word, len(results))
    next(states)
    for k, (elapsed, result) in enumerate(results, 1):
        t += elapsed
        _, tape = next(states)
        n = k+len(tape)
        q = ((body(tape)+1) << (3*k))-body(word)-1
        h = q+2*(body(word)+1)
        if (t != book.period*(q+shift(k, n))
                or 2*result.top != t-row.start
                or result.rank != h
                or command(h) != (k, int(tape[0]) if tape else None)):
            raise AssertionError((k, t, elapsed, result, tape))
        answers.append((t, elapsed, result))
    return method, count, answers


def arithmetic(panel, word, limit):
    """Test the eight-rule arithmetic on calculated ranks, without raw samples."""
    program = Program(table(panel))
    tape = weave(word)
    if not tape.startswith("1"):
        raise ValueError("the complete compilers all begin high")
    book = Book.make(program)
    t0 = 32*book.period << (3*len(tape))
    top0 = 2*(book.period*(body(tape)+1)+1)
    size, amount = book.entries[0]
    due = book.period*(1+(amount << (3*len(tape))) + shift(1, len(tape)+size))
    seen = 0
    for k, (_, v) in enumerate(program.states(tape, limit)):
        if not k:
            continue
        n = k+len(v)
        q = ((body(v)+1) << (3*k))-body(tape)-1
        t = book.period*(q+shift(k, n))
        h = peel((t+top0-2)//book.period)
        if (t != due or mark((t+top0)//2) != (not v) or 2*t0+top0+2 > t
                or command(h) != (k, int(v[0]) if v else None)
                or t > 16*(1 << k)*book.period*q or 8**k >= 2*q):
            raise AssertionError((k, t, due, h))
        seen += 1
        t0 = t
        wait = duration(book, h)
        if wait is None:
            break
        due = t+wait
    return seen


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="0")
    ap.add_argument("--word", default="1")
    ap.add_argument("--through", type=int, default=101952)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--arithmetic", help="check the eight-phase program given by this binary word")
    ap.add_argument("--limit", type=int, default=256)
    args = ap.parse_args()
    if args.arithmetic:
        n = arithmetic(args.arithmetic, args.word, args.limit)
        print(f"Arithmetic only, checked {n} eight-phase visits")
        return
    program = Program(tuple(args.rules.split(",")))
    method, count, results = replay(program, args.word, args.through, args.backend)
    print(f"{method}  stationary survey length {count}")
    for t, elapsed, result in results:
        k, bit = command(result.rank)
        text = "empty" if bit is None else str(bit)
        print(f"tick {t}  {elapsed} fresh pairs  H={result.top}  h={result.rank}  "
              f"k={k}  head {text}  next {result.wait}")


if __name__ == "__main__":
    main()
