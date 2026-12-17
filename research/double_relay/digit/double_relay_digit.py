"""A four-label Rule 30 controller feeding arithmetic into the next zero test."""
import argparse
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map


class Table(NamedTuple):
    jump: tuple
    accept: tuple


# Input label 2*g+c carries a separate state bit g and a credit c.
# State 2 of the five-packet library is unused at valid boundaries.
_INDEX = (0, 1, 3, 4)
_LABEL = (0, 1, 0, 2, 3)
_ID = tuple(range(5))
FEEDBACK = Table(((0, 1), (0, 1), (2, 3), (2, 3)), (0, 1, 0, 1))


def _check(w, q, table):
    if not isinstance(w, int) or w < 0 or not isinstance(q, int) or not 0 <= q <= 3:
        raise ValueError("expected a natural magnitude and label 0 through 3")
    if (not isinstance(table, Table) or len(table.jump) != 4 or len(table.accept) != 4
            or any(b not in (0, 1) for b in table.accept)
            or any(len(r) != 2 or any(not isinstance(x, int) or not 0 <= x < 4 for x in r)
                   for r in table.jump)):
        raise ValueError("expected four binary exits and four acceptance bits")


def maps(w, table=FEEDBACK):
    """Load every possible destination before seeing a single label."""
    _check(w, 0, table)
    while w:
        yield from (_ID,)*(w+1+w//2)
        b = w & 1
        yield tuple(_INDEX[s ^ b] for s in _LABEL)
        yield _ID
        yield tuple(_INDEX[table.jump[s ^ b][s & 1]] for s in _LABEL)
        w //= 2
    yield tuple(1-int(table.accept[s]) for s in _LABEL)


def install(w, q=2, table=FEEDBACK, backend="auto"):
    """A finite patch with an alternating left side and a blank right side."""
    _check(w, q, table)
    commands = tuple(code for f in maps(w, table) for code in codes(compile_map(f)))
    program = commands+SEAL+(280326,)*41
    n = len(program)
    d = 8*((7*n+47)//48)
    tape = compact(program, d, 1, backend)
    if tape is None:
        d = 2048*n
        tape = fast(program, d, 1, backend)
    m = n+d
    data = (tape+f"{PACKETS[_INDEX[q]]:08b}"[::-1]+"1"
            +"0"*(12*m+15)+"1"+"0"*(36*m+47+w)+"1")
    return Row(data, -66*m, "10")


def position(row):
    """Recover (M,w,t) from three freely propagating fronts."""
    if "1" in row.right:
        raise ValueError("expected a blank right exterior")
    g = row.start+row.data.rindex("1")
    h = row.start+row.data.rindex("1", 0, g//2-row.start+1)
    f = row.start+row.data.rindex("1", 0, h//2-row.start+1)
    m, remainder = divmod(h-f-16, 12)
    w, t = g-h-36*m-48, f-6*m-8
    if remainder or not 0 <= w < m or not 0 <= t <= 6*m:
        raise ValueError("invalid timing markers")
    return m, w, t


def _window(row, t, j, width):
    z = int(cone(row, j-t, j+t+width)[::-1], 2)
    for _ in range(t):
        z ^= (z >> 1) | (z >> 2)
    return z & ((1 << width)-1)


def _job(w, t):
    """Skip whole normalized rounds. The label is never used for timing."""
    while w:
        elapsed = 130*(w+4+w//2)
        if t < elapsed:
            j, age = divmod(t, 130)
            if j <= w:
                return "load", j, w-j, age
            u = min(j-w-1, w//2)
            return "pair", w-2*u, u, t-130*(w+1+u)
        w //= 2
        t -= elapsed
    return "load", 0, 0, t


def current(row):
    """Decode a current instruction. Supply neither a table nor the previous state."""
    m, w, t = position(row)
    job, a, b, age = _job(w, t)
    if age not in (0, 1, 2, 130, 131):
        return None
    center = 6*m-60*((t-age)//130)
    if job == "load" and not a and not b and age:
        if age == 1:
            return ("sink" if _window(row, 129, center-53, 1) else "stop"), None, 0, 0
        return None
    forward = 0 if not age else (130 if age <= 130 else 260)
    bits = _window(row, forward-age, center-60*(forward//130)+6, 2)
    q = 2*(1-(bits & 1))+(bits >> 1)
    if age and job == "pair" and a == 1:
        q ^= 1
    c = q & 1
    if job == "load":
        if not a:
            if age == 0:
                return "openY", q, 0, b
            if age == 1:
                return "gift", q, 0, b-1
            if c:
                return "extra", q, 1, b-1
        elif age == 0:
            return "back", q, a+c, b
        elif age == 1 and b:
            return "add", q, a+c, b-1
    elif not age:
        return "first", q, a+c, b
    elif a+c >= 2 and age in (1, 2):
        return ("second" if age == 1 else "pay"), q, a+c-age, b
    elif age == 130 and a+c:
        return ("second" if a+c == 1 else "first"), q, 0, b+(a+c == 2)
    elif age == 131 and a+c == 2:
        return "trim", q, 0, b+1
    return None


class Visit(NamedTuple):
    tick: int
    label: str
    state: int | None
    x: int
    y: int


class Decision(NamedTuple):
    groups: int
    tick: int
    site: int
    odd: int


class Trace(NamedTuple):
    visits: tuple
    decisions: tuple
    hits: tuple
    date: int


def replay(row, edit=None):
    """Check every detector tick and each possible instruction on one orbit.

    With edit=i, reverse the live decision at its common presentation
    time, after reading the unedited instruction, in zero-based round i.
    """
    m, w, origin = position(row)
    if (origin or row.start != -66*m or row.left != "10"
            or len(row.data) != 120*m+73+w):
        raise ValueError("expected an initial Digit installation")
    if edit is not None and (not isinstance(edit, int) or not 0 <= edit < w.bit_length()):
        raise ValueError("expected an existing round")
    date = 13*m+4
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, 54*m+73+w)[::-1], 2)
    visits, tests, hits = [], [], []
    switch = 130*(w+2+w//2)
    active = True
    for tick in range(end+1):
        if active and tick % 130 in (0, 1, 2):
            c = 6*m-60*(tick//130)
            if tick % 130 == 0:
                packet = (raw >> (c-lo-tick)) & 255
                if packet not in (78, 238, 50, 178):
                    raise AssertionError(("invalid packet", tick, packet))
            state = current(Row(f"{raw:b}"[::-1], lo+tick))
            if state is not None:
                visits.append(Visit(tick, *state))
                active = state[0] not in ("stop", "sink")
            if tick == switch and w:
                odd = packet >> 7
                if edit == len(tests):
                    if packet not in (50, 178):
                        raise ValueError("one-site edits require state 2 or 3")
                    raw ^= 1 << (c+7-lo-tick)
                tests.append(Decision(w, tick, c+7, odd))
                w //= 2
                switch += 260+130*(w+2+w//2)
        if (raw >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        raw ^= (raw >> 1) | (raw >> 2)
    if active or w:
        raise AssertionError("missing terminal decision")
    return Trace(tuple(visits), tuple(tests), tuple(hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("magnitude", type=int)
    parser.add_argument("--state", type=int, default=2)
    parser.add_argument("--edit", type=int, metavar="ROUND")
    parser.add_argument("--jumps", default="01012323", help="two destinations per label")
    parser.add_argument("--accept", default="0101", help="one bit per label")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        if len(args.jumps) != 8:
            raise ValueError("expected eight destinations")
        jumps = tuple(tuple(map(int, args.jumps[j:j+2])) for j in range(0, 8, 2))
        table = Table(jumps, tuple(map(int, args.accept)))
        result = replay(install(args.magnitude, args.state, table, args.backend), args.edit)
    except ValueError as e:
        parser.error(str(e))
    for item in result.visits:
        print(item)
    for item in result.decisions:
        print(item)
    print("Detector date", result.date, "hits", result.hits)
