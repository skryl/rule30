"""Replay the stationary locator on small finite Queue seeds.

Raw pairs are (center, center | east). The blind survey sees neither the
advance nor the elapsed time. The anchored checker uses only the center.
"""
from functools import lru_cache

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import decode, prior, rank, start, triangle
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program, binary


def _next(row):
    return (row << 2) ^ ((row << 1) | row)


def _row(core, age):
    row = int(binary(core)[::-1], 2)
    for _ in range(age):
        row = _next(row)
    return row


def _trace(row, site, size):
    out = []
    for k in range(size):
        pair = (row >> (site+k)) & 3
        out.append((pair & 1, int(bool(pair))))
        row = _next(row)
    return tuple(out)


def record(core, advance, elapsed, last):
    """Sites 0,1 after advancing the master in the right-moving frame,
    then waiting elapsed ordinary ticks. Includes the final sample.
    """
    if min(advance, elapsed, last) < 0 or not core.startswith("1"):
        raise ValueError("expected a rooted master and nonnegative times")
    return _trace(_row(core, advance+elapsed), 2*advance+elapsed, last+1)


def choices(core, pairs):
    """Check all advance/offset splits of the measured western extent.

    Process master ages in increasing order. The initial western prefix
    filters mismatches before the exact whole-record comparison.
    """
    pairs = tuple(pairs)
    if not pairs or not core.startswith("1"):
        raise ValueError("expected a rooted master and a nonempty recording")
    west = triangle(pairs)
    y = max(0, west.bit_length()-1)
    west = int(f"{west:b}"[::-1], 2)
    mask = (1 << (y+1))-1
    row = _row(core, 0)
    for age in range(y+1):
        if 2*age >= y and row & mask == west and _trace(row, y, len(pairs)) == pairs:
            yield y-age, 2*age-y
        row = _next(row)


def survey(core, pairs):
    results = iter(choices(core, pairs))
    answer = next(results, None)
    return answer if next(results, None) is None else None


def read(program, pairs):
    """Suppress invalid Queue stamps in addition to ambiguous readings."""
    q = Board(0, header(program))
    result = survey(q.header, pairs)
    if result is None:
        return None
    a, s = result
    quotient, residue = divmod(a-1, q.P)
    if residue or quotient <= 0:
        return None
    try:
        return decode(quotient-1), s
    except ValueError:
        return None


def station(program, initial, offset=0):
    """The raw rightmost site at release, with any partial preparation."""
    core, advance = start(program, initial)
    if not 0 <= offset <= advance:
        raise ValueError("offset must be within preparation")
    row = _row(core, offset)
    site = advance+len(core)-1+offset
    while True:
        yield (row >> site) & 1
        row = _next(row)
        site += 1


@lru_cache(maxsize=512)
def _calibration(program, prefix):
    core, a = start(program, prefix)
    q = Board(0, header(program))
    times = [len(core)-1+q.distance(3*len(prefix)+d) for d in (1, 2)]
    origin = 2*a+len(core)-1
    return tuple((t, (_row(core, a+t) >> (origin+t)) & 1) for t in times)


def addresses(program, proposed):
    """Stationary queries relative to the first high, including the end."""
    return tuple(t for i in range(len(proposed)+1)
                 for t, _ in _calibration(program, proposed[:i]))


def passes(program, proposed, query):
    """Return whether the stationary samples authenticate this full word."""
    for i in range(len(proposed)+1):
        (a, x), (b, y) = _calibration(program, proposed[:i])
        symbol = "1" if query(a) != x else "0" if query(b) != y else ""
        if symbol != proposed[i:i+1]:
            return False
    return True


def verify(program, initial, tick):
    """The external tag computation in the eight-rule singleton test."""
    if len(program.rules) != 8 or tick < 0:
        raise ValueError("expected eight rules and a nonnegative tick")
    period = Board(0, header(program)).P
    n = rank(tick//period)
    target = encode("0")
    if n % 8 or tick != period*(launch(3*n, target)-launch(0, initial)):
        return False
    for _, tape in program.states(initial, n):
        pass
    return tape == target


def ring(program, tick, query):
    """One proposed ordinary tick, relative to arming. No ordinal input."""
    initial = prior(tick//Board(0, header(program)).P)
    return (verify(program, initial, tick)
            and 1_000_000*addresses(program, initial)[-1] < tick
            and passes(program, initial, query))


if __name__ == "__main__":
    from itertools import islice

    tiny = Program(("",))
    for word, elapsed in (("", 73), ("1", 35), ("01", 48)):
        master, a = start(tiny, word)
        pairs = record(master, a, elapsed, 2*a+elapsed)
        print("blind", len(pairs), "samples", read(tiny, pairs))
        times = addresses(tiny, word)
        raw = tuple(islice(station(tiny, word, a//3), a-a//3+times[-1]+1))
        edge = raw.index(1)
        print("armed", edge, "queries", times,
              passes(tiny, word, lambda t: raw[edge+t]))
