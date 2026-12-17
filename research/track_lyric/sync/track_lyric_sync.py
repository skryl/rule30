"""Uniform capture on two fixed physical columns of the ordinary Queue.

Between visits retain just one delay. Capture starts when its remaining
value first reaches three times a power of two. At zero, the only data
is the fresh list of pairs. The alert examines the distance between the
leading two high bits of the measured diagonal depth modulo three.
"""
from argparse import ArgumentParser
from itertools import islice

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_probe import Book, Result, command, edge, survey
from research.track_lyric.station.track_lyric_station import calibrate
from research.track_lyric.west.track_lyric_west import width


def stride(book):
    return max(1, max(size for size, _ in book.entries))


def distance(top):
    first = top.bit_length()-1
    if first < 0:
        raise ValueError("empty diagonal")
    tail = top ^ (1 << first)
    if not tail:
        raise ValueError("missing second high bit")
    return first - (tail.bit_length()-1)


def alert(top):
    return distance(top) % 3 == 0


def measure(book, top):
    """Compute a new delay or report from the measured depth alone."""
    lead = 1 << (top.bit_length()-1)
    h = (top-lead-1)//(book.period//2)
    if alert(top):
        return Result(top, h, None)
    k, a = command(h)
    if a is None:
        raise AssertionError("missing positive depth marker")
    amount = book.entries[k % len(book.entries)][1] if a else 0
    cost = ((1 if a else 3) << (3*k))+(amount << (3*width(h)))
    wait = 2*lead*((1 << (3*stride(book)))-1)+book.period*cost
    return Result(top, h, wait)


def initial(book, count):
    """One startup at the completion deadline of the length survey."""
    start = 12*book.period << (3*count)
    launch = book.period*(1+(book.entries[0][1] << (3*count)))
    return start, launch + (book.period << (3*(count+1+stride(book))))-start


def windows(book, pairs, wait):
    pairs = iter(pairs)
    while wait is not None:
        if wait < 3:
            raise ValueError("invalid delay")
        # The first remaining value of the form 3 * 2^i in the countdown.
        size = 3 << ((wait//3).bit_length()-1)
        for _ in islice(pairs, wait-size):
            pass
        fresh = list(islice(pairs, size))
        if len(fresh) < size:
            return
        reply = measure(book, edge(fresh))
        yield wait, size, reply
        wait = reply.wait
        del fresh, size, reply


def replay(program, word, through=265792, backend="auto"):
    book = Book.make(program)
    upper = through//(12*book.period)
    if not word.startswith("1") or not upper or book.period*(body(word)+1)+1 > through:
        raise ValueError("need a leading high and a longer horizon")
    controls = calibrate(program, width(upper), limit=through)
    row = encode(program, word, backend)
    method, raw = sample(row, [(t, 0, 2) for t in range(through+1)], backend)
    count = survey(controls, raw)
    start, wait = initial(book, count)
    data = list(windows(book, raw[start+1:], wait))

    # Validate after the receiver has finished, using the original program.
    if count != len(word):
        raise AssertionError("bad size survey")
    states = program.states(word, len(data))
    next(states)
    t = start
    events = []
    for k, (elapsed, size, reading) in enumerate(data, 1):
        t += elapsed
        _, v = next(states)
        q = ((body(v)+1) << (3*k))-body(word)-1
        epoch = book.period << (3*(count+1+stride(book)*k))
        if (t != epoch+book.period*q or size*4 != 3*epoch
                or 2*reading.top != t-row.start or alert(reading.top) != (not v)
                or reading.rank != q+2*(body(word)+1)
                or command(reading.rank) != (k, int(v[0]) if v else None)):
            raise AssertionError((k, t, size, reading))
        events.append((t, size, reading))
    return method, count, events


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="0")
    ap.add_argument("--word", default="1")
    ap.add_argument("--through", type=int, default=265792)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    method, count, events = replay(Program(tuple(args.rules.split(","))),
                                   args.word, args.through, args.backend)
    print(f"{method}  survey length {count}")
    for t, size, r in events:
        print(f"ticks {t-size+1}..{t}  {size} pairs  H={r.top}  "
              f"gap {distance(r.top)}  alarm {int(alert(r.top))}  next {r.wait}")


if __name__ == "__main__":
    main()
