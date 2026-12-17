"""Mutable register digits in a stationary two-counter Rule 30 simulation."""
import argparse
from typing import NamedTuple

from research.double_relay.digit.double_relay_digit import Table, _check, _job, _window, position
from research.double_relay.digit.double_relay_digit import install as digit_install
from research.general.orbits.orbits import cone
from research.two_feedback.five.two_feedback_five import DETECTOR


# On Y=4*w+2*h+r, replace the low digit by 2*r + ((w mod 2) XOR h).
SPIN = Table(((0, 2), (1, 3), (1, 3), (0, 2)), (0, 1, 1, 0))


class Visit(NamedTuple):
    tick: int
    label: str
    x: int
    y: int


class Decision(NamedTuple):
    tick: int
    site: int
    digit: int
    quotient: int
    written: int


class Trace(NamedTuple):
    visits: tuple
    decisions: tuple
    hits: tuple
    date: int


def compile_table(table):
    """Reindex H(v,r) to the four-state packet's pair of inputs."""
    _check(0, 0, table)
    rows = tuple(tuple(table.jump[2*((a & 1) ^ e)+a//2][a & 1]
                       for e in range(2)) for a in range(4))
    return Table(rows, table.accept)


def install(y, table=SPIN, backend="auto"):
    """Load X=0, Y=y at check0, the common entry of every positive round."""
    if not isinstance(y, int) or y < 4:
        raise ValueError("expected Y at least four")
    return digit_install(y//4, y % 4, compile_table(table), backend)


def _packet(wire):
    return 2*(1-(wire & 1))+(wire >> 1)


def _pair(x, y, phase):
    count, op = divmod(phase, 3)
    return ("first", "second", "pay")[op]+str((y+count) % 4), x-2*count-op, y+count


def _inspect(job, n, u, age, read):
    # read(dt, offset, width) samples relative to this job's starting center.
    if age >= 17:
        return None
    if job == "load" and not n and not u and age:
        if age == 1:
            return ("sink" if read(129, -53, 1) else "stop"), 0, 0
        return None
    digit = _packet(read(130-age, -54, 2) if age else read(0, 6, 2))
    if job == "load":
        if not n and not u:
            return "check"+str(digit), 0, 0
        if not n:
            if age < 4:
                return "check"+str(age), 0, 4*u+digit-age
            if age < 8:
                return "give"+str(age-3), age-4, 4*(u-1)+digit
            return None
        if (u and age < 8) or (not u and age <= 2*digit):
            return ("pull" if age % 2 == 0 else "push"), 4*n+age//2, 4*u+digit-(age+1)//2
        if not u:
            v = 2*(n % 2)+digit//2
            t = age-(2*digit+1)
            if t < 3*v+digit % 2:
                return _pair(4*n+digit, 0, t)
        return None
    if n < 2 and age:
        # Undo the first map. The replacement digit comes from the
        # next actual packet, so no correction table is needed.
        digit ^= n
    v = 2*(n % 2)+digit//2
    if n >= 2:
        if age < 12:
            r = digit % 2
            return _pair(8*(n//2)+r, 4*u+v, age+r)
        return None
    if not age:
        return ("second" if digit % 2 else "first")+str(v), 0, 4*u+v
    out = _packet(read(390-age, -174, 2))
    delta = abs(out-v)
    if age <= delta:
        name, sign = ("inc", 1) if out > v else ("dec", -1)
        return name+str(delta-age+1), 0, 4*u+v+sign*(age-1)
    left = age-delta-1
    if not u and left < out:
        return "check"+str(left), 0, out-left
    return None


def current(row):
    """Read a single row, with no table, input or previous configuration."""
    m, w, t = position(row)
    job, n, u, age = _job(w, t)
    center = 6*m-60*((t-age)//130)

    def read(dt, i, width):
        return _window(row, dt, center+i, width)

    return _inspect(job, n, u, age, read)


def replay(row, edit=None):
    """Follow one physical run, optionally flipping the low digit at an X zero.

    The trace includes the instruction seen before the edit. Both
    alternatives have exactly the same tested counter amounts.
    """
    m, w, origin = position(row)
    if (not w or origin or row.start != -66*m or row.left != "10"
            or len(row.data) != 120*m+73+w):
        raise ValueError("expected an initial register installation")
    if edit is not None and (not isinstance(edit, int) or not 0 <= edit < w.bit_length()):
        raise ValueError("expected an existing round")
    date = 13*m+4
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, 54*m+73+w)[::-1], 2)
    visits, decisions, hits = [], [], []
    last = None
    active = True
    for tick in range(end+1):
        if active and tick % 130 < 17:
            job, n, u, age = _job(w, tick)
            center = 6*m-60*((tick-age)//130)
            ref = center-lo-tick

            def read(dt, i, width):
                word = (raw >> (ref+i-dt)) & ((1 << (2*dt+width))-1)
                for _ in range(dt):
                    word ^= (word >> 1) | (word >> 2)
                return word & ((1 << width)-1)

            if tick % 130 == 0:
                packet = read(0, -60*(age//130), 8)
                if packet not in (78, 238, 50, 178):
                    raise AssertionError(("invalid packet", tick, packet))
            if last is not None and tick == last.tick+390:
                if _packet(read(0, 6, 2)) != last.written:
                    raise AssertionError(("missing digit", tick))
                last = None
            state = _inspect(job, n, u, age, read)
            if state is not None:
                visits.append(Visit(tick, *state))
                active = state[0] not in ("stop", "sink")
            if job == "pair" and n < 2 and not age:
                a = _packet(read(0, 6, 2))
                if state[1] or (a & 1) != state[0].startswith("second"):
                    raise AssertionError(("wrong zero test", tick))
                if edit == len(decisions):
                    if a < 2:
                        raise ValueError("one-site edits require digit 2 or 3")
                    raw ^= 1 << (ref+7)
                last = Decision(tick, center+7, a, state[2], _packet(read(390, -174, 2)))
                decisions.append(last)
        if (raw >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        raw ^= (raw >> 1) | (raw >> 2)
    if active or last is not None or len(decisions) != w.bit_length():
        raise AssertionError("missing terminal decision")
    return Trace(tuple(visits), tuple(decisions), tuple(hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, metavar="ROUND")
    parser.add_argument("--write", default="02131302", help="digits for quotient digit, then parity")
    parser.add_argument("--accept", default="0110", help="one bit per terminal digit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        if len(args.write) != 8:
            raise ValueError("expected eight digits")
        rows = tuple(tuple(map(int, args.write[i:i+2])) for i in range(0, 8, 2))
        table = Table(rows, tuple(map(int, args.accept)))
        result = replay(install(args.y, table, args.backend), args.edit)
    except ValueError as e:
        parser.error(str(e))
    for item in result.visits:
        print(item)
    for item in result.decisions:
        print(item)
    print("Detector date", result.date, "hits", result.hits)
