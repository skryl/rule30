"""One physical rate bit changes an entire two-counter transfer in Rule 30."""
import argparse
from typing import NamedTuple

from research.double_relay.digit.double_relay_digit import _job, _window, install as digit_install, position
from research.double_relay.radix.double_relay_radix import SPIN, Visit, _packet, compile_table
from research.general.orbits.orbits import cone
from research.two_feedback.five.two_feedback_five import DETECTOR


class Decision(NamedTuple):
    tick: int
    site: int
    digit: int
    x: int
    rate: int
    written: int


class Group(NamedTuple):
    tick: int
    group: int
    x: int
    y: int
    debit: int
    credit: int


class Trace(NamedTuple):
    visits: tuple
    decisions: tuple
    groups: tuple
    hits: tuple
    date: int


def stride(high):
    return 4+8*high


def weight(w, digit):
    return stride(digit//2)*w+digit


def install(y, backend="auto"):
    """Encode check0 with X=0, Y=4*w+a or 12*w+a according to the high bit."""
    if not isinstance(y, int) or y < 4:
        raise ValueError("expected a positive group count")
    w, digit = divmod(y, stride(y % 4 // 2))
    if digit >= 4:
        raise ValueError("digits 2 and 3 require 12*w+2 or 12*w+3")
    return digit_install(w, digit, compile_table(SPIN), backend)


def _pairs(x, y, t):
    i, phase = divmod(t, 3)
    op = ("first", "second", "pay")[phase]
    return op+str((x+i) % 4), x+i, y-2*i-phase


def _pay(h, out, x, y, count, age, short):
    # take and give carry the number of unit steps remaining *after* this one.
    if age < count:
        return f"take{short}_{h}_{out}_{count-age-1}", x-age, y
    k = age-count
    award = out if short else stride(out//2)
    if k < award:
        return f"give_{h}_{out}_{award-k-1}", x-count, y+k
    return None


def _inspect(job, n, u, age, read):
    if age >= 24:
        return None
    if job == "load" and not n and not u and age:
        if age == 1:
            return ("sink" if read(129, -53, 1) else "stop"), 0, 0
        return None
    digit = _packet(read(130-age, -54, 2) if age else read(0, 6, 2))
    if job == "pair" and n < 2 and age:
        digit ^= n
    h, r = divmod(digit, 2)
    size = stride(h)
    out = 2*r+((n % 2) ^ h)
    if job == "load":
        if not n and not u:
            return "check"+str(digit), 0, 0
        if u:
            y = weight(u, digit)
            if age >= 3*size//2+((3*h+r) if u == 1 else 0):
                return None
            if not n:
                if age < 4:
                    return "check"+str(age), 0, y-age
                if age < 6:
                    return "give"+str(age-3), age-4, y-4
                return _pairs(2, y-4, age-6)
            return _pairs(size*n//2, y, age)
        x = size*n//2+h
        if not age:
            return ("second" if r else "first")+str(x % 4), x, 0
        return _pay(h, out, x, 0, size*(n % 2)//2+h, age-1, 1)
    x, y = size*(n//2), weight(u, out)
    if not age:
        return f"pull{h}_{out}", x, y
    if n >= 2:
        return _pay(h, out, x, y, size, age, 0)
    if not u and age <= out:
        return "check"+str(age-1), 0, out-(age-1)
    return None


def current(row):
    """Read the source instruction using one row and at most 129 future ticks."""
    m, w, t = position(row)
    job, n, u, age = _job(w, t)
    center = 6*m-60*((t-age)//130)

    def read(dt, i, width):
        return _window(row, dt, center+i, width)

    return _inspect(job, n, u, age, read)


def replay(row, edit=None):
    """Evolve a single installation, optionally flipping site 7 at one Y zero.

    The visit at that tick is recorded before the edit. The resulting
    payment rate, groups, written digit and alarm come from the edited run.
    """
    m, w, origin = position(row)
    if (not w or origin or row.start != -66*m or row.left != "10"
            or len(row.data) != 120*m+73+w):
        raise ValueError("expected an initial installation")
    if edit is not None and (not isinstance(edit, int) or not 0 <= edit < w.bit_length()):
        raise ValueError("expected an existing round")
    date = 13*m+4
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, 54*m+73+w)[::-1], 2)
    visits, decisions, groups, hits = [], [], [], []
    pending = None
    active = True
    for tick in range(end+1):
        if active and tick % 130 < 24:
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
            state = _inspect(job, n, u, age, read)
            if state is not None:
                visits.append(Visit(tick, *state))
                active = state[0] not in ("stop", "sink")
            if not age:
                a = _packet(read(0, 6, 2))
                if job == "load":
                    if pending is not None:
                        decisions.append(Decision(*pending, a))
                        pending = None
                    if not u and n:
                        if state[2] or (a & 1) != state[0].startswith("second"):
                            raise AssertionError(("wrong zero test", tick))
                        if edit == len(decisions):
                            if a < 2:
                                raise ValueError("one-site edits require digit 2 or 3")
                            raw ^= 1 << (ref+7)
                        pending = tick, center+7, a, state[1], stride(read(0, 7, 1))
                else:
                    debit, credit = stride(a//2), stride(a % 2)
                    if pending is None or credit != pending[-1]:
                        raise AssertionError(("wrong payment rate", tick))
                    groups.append(Group(tick, u, state[1], state[2], debit, credit))
        if (raw >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        raw ^= (raw >> 1) | (raw >> 2)
    if active or pending is not None or len(decisions) != w.bit_length():
        raise AssertionError("missing terminal decision")
    return Trace(tuple(visits), tuple(decisions), tuple(groups), tuple(hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, metavar="ROUND")
    parser.add_argument("--all", action="store_true", help="show every instruction and group")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(install(args.y, args.backend), args.edit)
    except ValueError as e:
        parser.error(str(e))
    for item in result.visits:
        if args.all or item.label in ("check0", "sink", "stop"):
            print(item)
    for item in result.decisions:
        print(item)
    if args.all:
        for item in result.groups:
            print(item)
    print("Detector date", result.date, "hits", result.hits)
