"""Check an eight-appendant tag run, its candidate rank and the literal filter.

The small circuit replay starts at its contact. The very large Queue
installation and calibration are covered separately by the Lean proof.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import PLATE, date
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import check as check_trace, trace
from research.compass.four_signed.compass_four_signed import inverse
from research.compass_queue.overview.compass_queue import launch
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Program, binary
from research.two.barrington.two_barrington import count, script
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS, evaluate, execute
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

A = "1000"
D = "0010"
Z = "0"*8
PROGRAM = Program(("", A, "0", Z, A, A, D, ""))


def parity(v):
    p = 0
    for b in binary(v):
        p ^= int(b)
    return p


def raw(v, b):
    if b not in (0, 1):
        raise ValueError("expected a binary selector")
    prefix = "1"+str(int(b)) if parity(v) else str(int(b))+"1"
    quiet = "".join(Z if c == "1" else "00010000" for c in prefix+v)
    slots = "".join("0000"+c+"000" for c in str(int(b))+v+"1")
    return quiet+slots+"0000"+D


def horizon(n):
    return 24*n+61


def appointment(v):
    return (1 << (3*horizon(len(v))))-launch(0, raw(v, parity(v)))


def power(k):
    return k > 0 and k & (k-1) == 0


@lru_cache(maxsize=None)
def query(n, i=0, k=0):
    """Build the unvalued formula without reading v or the selector."""
    if n == 0:
        return ("neg", ("zero",)) if power(k+2+k % 2) else ("zero",)
    q = ("atom", i)
    hi = ("both", q, query(n-1, i+1, k+1))
    lo = ("both", ("neg", q), query(n-1, i+1, k))
    return "neg", ("both", ("neg", hi), ("neg", lo))


def controls(v):
    binary(v)
    return tuple(int(v[p[1]]) if isinstance(p, tuple) else p
                 for p in script(query(len(v))))


def release(s):
    return _evolve(80 | (PACKETS[s] << 8), 6) & 1


def audit():
    """Check all 16 possible eastern guard continuations."""
    guard = {_evolve(80 | (b << 8), 4) & 15 for b in range(16)}
    if len(guard) != 1:
        raise AssertionError("discharge does not protect its western side")
    if tuple(map(release, range(5))) != (1, 1, 0, 0, 0):
        raise AssertionError("bad release bit")


class Result(NamedTuple):
    population: int
    candidate: int
    age: int
    contact: bool
    permits: bool
    active: int
    tape: str
    halted: bool


def check(v, b):
    """Recompute every real source command through the common horizon."""
    w = raw(v, b)
    n, k = len(v), 2+v.count("1")+b
    i = horizon(n)
    path = list(PROGRAM.states(w, i))
    if len(w) != 8*(2*n+5) or len(path) != i+1:
        raise AssertionError("wrong initial length or early termination")
    generated = Z*(n+3-k)+A*(k-1)+D
    if path[len(w)] != (0, generated):
        raise AssertionError("unexpected generated tape")
    halted = path[-1][1] == ""
    age = appointment(v)
    rank = launch(0, w)+age
    target = 1 << (3*i)
    contact = rank == target
    permits = power(2+v.count("1")+parity(v))
    if halted != power(k) or halted != (contact and permits):
        raise AssertionError("incorrect exhaustion test")
    if contact != (parity(v) == b):
        raise AssertionError("incorrect match")
    if not contact:
        low = 10+24*parity(v)
        delta = (1 << (61+24*n))-(1 << low)
        if rank != target+(1-2*parity(v))*delta or rank >> low & 63 not in (1, 63):
            raise AssertionError("incorrect mismatch offset")
    j = i
    if halted:
        tape = ""
    else:
        while j and launch(3*j, path[j][1]) > rank:
            j -= 1
        p, tape = path[j]
        if (not tape or p % 4 != 1 or j+len(tape) != i
                or tape != A*(len(tape)//4) or path[j+1][1] != tape[1:]+A
                or not launch(3*j, tape) < rank < launch(3*j+3, path[j+1][1])):
            raise AssertionError("candidate outside a productive command")
    return Result(k, i, age, contact, permits, j, tape, halted)


def circuit(v, contact):
    """Replay every 13-tick packed turn, with no Queue or oscillator."""
    pins = controls(v)
    if len(pins) != count(query(len(v)))-1:
        raise AssertionError("wrong script length")
    s = execute(pins, 3+int(contact))
    if s != evaluate(pins, 3+int(contact)):
        raise AssertionError("incorrect five-state run")
    return release(s)


def install(pins, contact, suffix=0):
    """Build one finite cone from the controller input through both alarms.

    The preparer uses a blank hypothetical register to invert the lower
    word. The actual free contact is inserted only at the very end.
    """
    if contact not in (0, 1) or suffix < 0 or any(c not in (0, 1) for c in pins):
        raise ValueError("unexpected control, contact or suffix")
    t = 39*len(pins)+6
    due = date(t)
    origin = due+161
    base = 41*(t+7)
    zero = base+33+18*len(pins)+2
    high = 0
    for b in pins:
        for op in SLOTS[b]:
            high = _evolve((high << 19) | op, 13)
    high = _evolve((high << 8) | 80, 6)
    width = 57*len(pins)+8
    wall = "".join(str((COLUMNS[i % 533] >> 6) & 1) for i in reversed(range(base-t)))
    target = wall+f"{PLATE:032b}"[::-1]+f"{high:0{width}b}"[::-1]
    if len(target) != zero-1:
        raise AssertionError("wrong inverse strip")
    positive = inverse(t, target)
    medium = "".join(str(x & 1) for x in COLUMNS)
    west = int((medium*(origin//533+1))[:origin+1], 2)
    row = west | (int(positive[::-1], 2) << (origin+1))
    row |= (PACKETS[3+int(contact)] | (suffix << 8)) << (origin+zero)
    return row, origin, due, origin+zero+7


def replay(pins, contact, suffix=0):
    """Observe a single autonomous Rule 30 cone from the free contact onward."""
    row, origin, due, _ = install(pins, contact, suffix)
    result = trace(row, origin, 0, due+128)
    return check_trace(result, release(evaluate(pins, 3+int(contact))), due)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="selector first, using 0 for the empty string")
    parser.add_argument("--demo", action="store_true",
                        help="also replay contact AND one literal on four physical rows")
    args = parser.parse_args()
    w = binary(args.word) or "0"
    audit()
    print(check(w[1:], int(w[0])))
    if args.demo:
        for b in range(2):
            pins = tuple(b if isinstance(p, tuple) else p for p in script(("atom", 0)))
            for q in range(2):
                print("contact", q, "literal", b, replay(pins, q))
