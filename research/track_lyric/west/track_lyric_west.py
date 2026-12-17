"""Read the unedited Queue using one fixed path and one integer register.

The register E names the appointment t = P*(2**E + lag). Small panels
can replay even enormous t exactly. The moving right suffix has finite
period. We measure a full return, check divisibility, and verify every
reduced observation with a second implementation on the same raw row.
The arithmetic-only eight-rule check is separate.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, body, encode, header
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row
from research.track.signal.track_signal import encode as weave, table


def log2(n):
    return max(0, n.bit_length()-1)


def width(q):
    return log2(q)//3 + 1


def index(q):
    """Index of the first even octal digit, including the leading zero."""
    x = 7 * (q & ((1 << (3*width(q)))//7))
    return log2(x ^ (x+1))//3


def span(P, q):
    return 64*P << (q+1).bit_length()


def slot(P, q, i, d):
    return 8*(span(P, q)*(q+1)+i)+d


def decode(P, E):
    n, d = divmod(E, 8)
    h = n//(64*P)
    q = max(0, (h >> (log2(h)//2+1))-1)
    return q, n % span(P, q), d


def path(P, t):
    return t-3-decode(P, log2(t//P))[1]


def lag(q, d):
    return q + ((7 if d % 4 == 0 else 3) << (3*index(q)))


def advance(book, q, live, high):
    k = index(q)
    pop = (1 if high else 3) << (3*k)
    write = (book[k % len(book)] << (3*width(q))) if live and high else 0
    return q+pop+write


def turn(P, book, E, bit):
    """Next E, or None on the sole accepting transition."""
    q, _, d = decode(P, E)
    if d % 4 == 0:
        return E+1+bit
    if d % 4 == 2:
        nxt = advance(book, q, d >= 4, bit)
        return slot(P, nxt, 0, 4 if d >= 4 else 0)
    if not bit:
        return E+7
    if d == 5:
        return None
    return slot(P, 1+(book[0] << (3*index(q))), 0, 4)


@dataclass(frozen=True)
class Reading:
    E: int
    q: int
    i: int
    d: int
    raw: int
    tick: int  # Reduced physical date
    site: int  # Reduced physical site

    @property
    def live(self):
        return self.d >= 4


def read(P, book, sensor, live_limit, *, detached=None):
    """Stream real decisions. Only E is needed between scheduled reads.

    The live count is a finite test horizon. It never controls a choice
    of site or branch. The optional detached mode deliberately bypasses
    the survey. Its positive readings can be false alarms.
    """
    if detached is not None and detached < 0:
        raise ValueError("negative detached start")
    E = 1024*P if detached is None else slot(P, detached, 0, 4)
    while live_limit:
        q, i, d = decode(P, E)
        tick = P*lag(q, d)
        if lag(q, d).bit_length() > E or slot(P, q, i, d) != E:
            raise AssertionError("appointment overflow")
        site = tick-3-i
        bit = sensor(tick, site)
        yield Reading(E, q, i, d, bit, tick, site)
        nxt = turn(P, book, E, bit)
        if nxt is None:
            return
        if nxt <= E:
            raise AssertionError("noncausal date")
        if d == 6:
            live_limit -= 1
        E = nxt


def suffix_period(row, left, limit):
    """First return of the complete moving suffix from ray left east."""
    if row.right != "0":
        raise ValueError("need a blank eastern tail")
    start = int(cone(row, left, row.start+len(row.data))[::-1], 2)
    x = start
    for t in range(1, limit+1):
        x ^= (x >> 1) | (x >> 2)
        if x == start:
            return t
    raise ValueError("raise the period limit for a deeper suffix")


def clipped(data, stamp, width):
    """Exact suffix of the initial Queue patch by Queue.prepared."""
    full = "1"+data+"1"
    x = evolve(int(full[::-1], 2) << width, stamp)
    return Row(f"{x:0{width+len(full)}b}"[::-1], -width)


def check_reverse(data, stamp, left, queries):
    """Independent opposite bit order. Run from the original header."""
    right = len(data)+1
    mask = (1 << (right-left+1))-1
    x = int("1"+data+"1", 2)
    clock = 0
    for t, j, _, bit in queries:
        for _ in range(stamp+t-clock):
            x = (x ^ ((x << 1) | (x << 2))) & mask
        if ((x >> (right+t-j)) & 1) != bit:
            raise AssertionError("opposite bit order disagrees")
        clock = stamp+t


def replay(program, word, live_limit=2, backend="auto", limit=2_000_000, suffix=0, *, detached=None):
    if detached is None and (not program.rules[0] or not word.startswith("1")):
        raise ValueError("the first rule must write and the first input bit must be 1")
    if live_limit < 1:
        raise ValueError("positive live command count required")
    data = header(program)
    P = Board(0, data).P
    book = tuple(map(body, program.rules))
    stamp = P*(body(word)+1)+1
    if suffix < 0:
        raise ValueError("negative suffix size")
    if stamp > limit:
        raise ValueError("raise the replay limit for this input")
    row = clipped(data, stamp, suffix) if suffix else encode(program, word, backend)
    raw = Observer(row, len(book), len(data))

    def sensor(t, j):
        if t > limit:
            raise ValueError("raise the replay limit for this command")
        if suffix and j-t < -suffix:
            raise ValueError("increase the moving suffix width")
        return int(raw.window(t, j-t, j-t+1))

    readings = list(read(P, book, sensor, live_limit, detached=detached))
    left = min(r.site-r.tick for r in readings)
    cycle = suffix_period(row, left, limit)
    queries = sorted((r.tick, r.site, 1, r.raw) for r in readings)
    for r in readings:
        if P*pow(2, r.E, cycle) % cycle:
            raise AssertionError("the skipped ticks do not preserve the observed suffix")
    if suffix:
        check_reverse(data, stamp, left, queries)
        engine = "suffix"
    else:
        engine, bits = sample(row, [q[:3] for q in queries], backend)
        if [int(b) for b in bits] != [q[3] for q in queries]:
            raise AssertionError("raw light cone and moving suffix disagree")
    return P, cycle, engine, readings


def pairs(readings):
    """Diagnostic summary of each first nonzero pair, in A/B order."""
    for b, a in zip(readings[::2], readings[1::2], strict=True):
        if (a.q, a.i, a.d) != (b.q, b.i, b.d+1+b.raw):
            raise AssertionError("the B bit was not retained in the next date")
        if a.raw or b.raw:
            yield a, f"{a.raw}{b.raw}"


def eight(payload, letters, commands):
    """Arithmetic checks against literal CTS execution, without raw replay."""
    if not letters.startswith("0"):
        raise ValueError("Track words begin with a zero")
    p = Program(table(payload))
    w = weave(letters)
    book = tuple(map(body, p.rules))
    A = body(w)+1
    q = 0
    for k, (phase, tape) in enumerate(p.states(w, commands)):
        if q+A != ((body(tape)+1) << (3*k)) or index(q) != k:
            raise AssertionError("rank or absolute launch mismatch")
        if index(q+(1 << (3*k))) != k+1:
            raise AssertionError("first clearance did not expose the next rank")
        if k and width(q) != k+len(tape):
            raise AssertionError("wrong tail address")
        if k >= len(w) and (q >> (3*k)) != body(tape):
            raise AssertionError("wrong generated suffix")
        yield k, phase, tape, q
        if not tape:
            return
        q = 1+(book[0] << (3*len(w))) if k == 0 else advance(book, q, True, tape[0] == "1")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--live", type=int, default=2)
    parser.add_argument("--limit", type=int, default=2_000_000)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--suffix", type=int, default=0, help="exact moving suffix width")
    parser.add_argument("--detached", type=int, metavar="Q",
                        help="bypass startup and inspect a possibly spurious live chain at strobe Q")
    parser.add_argument("--eight", nargs=2, metavar=("PAYLOAD", "LETTERS"))
    parser.add_argument("--commands", type=int, default=128)
    args = parser.parse_args()
    if args.eight:
        steps = list(eight(*args.eight, args.commands))
        k, phase, tape, q = steps[-1]
        print("Arithmetic only", k, "commands, phase", phase, "length", len(tape),
              "elapsed strobe bits", q.bit_length())
        return
    p = Program(tuple(args.rules.split(",")))
    P, cycle, engine, readings = replay(
        p, args.word, args.live, args.backend, args.limit, args.suffix, detached=args.detached)
    print("P", P, "moving suffix period", cycle, "raw checks", len(readings), engine)
    print("mode     q  k  column  AB  final raw sample t = P*2^E + tick, x = t + ray")
    for r, code in pairs(readings):
        mode = "live" if r.live else "survey"
        print(mode, r.q, index(r.q), r.i, code, "E", r.E, "tick", r.tick, "ray", r.site-r.tick)
    if args.detached is not None:
        print("UNANCHORED", "empty pair" if readings[-1].d == 5 else "live at cutoff")
    else:
        print("HALT" if readings[-1].d == 5 else "live at cutoff")


if __name__ == "__main__":
    main()
