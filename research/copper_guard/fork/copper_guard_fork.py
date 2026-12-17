"""Dispatch a generated decision into an arbitrary cyclic tag execution.

The source replay checks all simulated states up to a supplied test bound.
Lean proves the infinite results. The optional direct native check covers
one full retained-strip period for the smallest zero-data program only.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import check_output

from research.compass.tally.compass_tally import evolve
from research.copper_guard.march.copper_guard_march import replay
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, binary, words
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


def encode(w):
    return "".join(c+"0"*11 for c in binary(w))


def span(p):
    return 12*len(p.rules)


def records(p, w, *, literal=False):
    offset = 6 if literal else 4
    return "".join("0"*(offset+int(c))+"1"+"0"*(span(p)-1-offset-int(c))
                   for c in binary(w))


def program(p):
    """Compile the dispatch and original program into one table."""
    rules = [""]*span(p)
    rules[0], rules[2], rules[3] = "11", "01", "0"
    for c in ("0", "1"):
        rules[7+int(c)] = records(p, c)
        rules[9+int(c)] = encode(c)
    for i, rule in enumerate(p.rules):
        rules[6+12*i] = encode(rule)
    return Program(tuple(rules))


def request(p, w, b):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    body = records(p, w, literal=True)
    return "1"+body+("1"+"0"*(len(body)+1) if b else "")


def stride(p):
    half = (len("".join(program(p).rules))+1)//2
    return 1 << (half+half.bit_length())


@dataclass(frozen=True)
class Run:
    first: int
    generated: str
    tick: int
    second: int
    stop: int | None
    origin: int
    due: int
    boundary: tuple


def check(p, w, b, steps=12):
    """Check both scans and every later twelve-command simulation boundary.

    A missing stop in the returned finite record does not prove liveness.
    A later stop on high is a missed stationary report.
    """
    if steps < 0:
        raise ValueError("negative step count")
    word = request(p, w, b)
    q = program(p)
    payload = records(p, w)
    width = 2+len(payload)
    first = width-1
    k = first+width
    second = k+width
    stop = second+12*len(w)
    limit = second+1+12*steps if b else stop
    expected = list(p.states(w, steps))
    generated = str(int(b))+"1"+payload
    activation = "0"*int(b)
    dates = []
    last = ""
    for j, (phase, tape) in enumerate(q.states(word, limit)):
        if j == first and (phase, tape) != (1, word[first:]+"11"+payload):
            raise AssertionError("incorrect initial records")
        if j == k and (phase, tape) != (3, generated):
            raise AssertionError("stored payload lost at flag")
        if j == second and (phase, tape) != (5, activation+encode(w)):
            raise AssertionError("conversion did not preserve tape")
        if b and j > second and (j-second-1) % 12 == 0:
            a, u = expected[len(dates)]
            if (phase, tape) != (6+12*a, encode(u)):
                raise AssertionError("mismatch at a simulated command")
            dates.append(j)
        last = tape
    if b:
        if len(dates) != len(expected) or bool(last) != bool(expected[-1][1]):
            raise AssertionError("wrong high continuation")
    elif last or j != stop:
        raise AssertionError("incorrect low empty")
    P = stride(p)
    tick = P*(age(k, generated)-age(0, word))
    short = request(p, w, 0)
    if tick != P*(age(k, "01"+payload)-age(0, short)):
        raise AssertionError("flag-dependent appointment")
    empty = P*(age(stop, "")-age(0, short))
    links = max(tick+1, (empty-tick+56)//129)
    due = tick+72+129*links
    if due < empty or (w and due-empty > 128):
        raise AssertionError("first-report allowance")
    return Run(k, generated, tick, second, None if last else j,
               31+41*links, due, tuple(dates))


def exhaustive():
    """All one- and two-rule programs with rules of length at most two."""
    count = 0
    for size in (1, 2):
        for rules in product(words(2), repeat=size):
            p = Program(rules)
            for w in words(3):
                a, b = (check(p, w, bit) for bit in (0, 1))
                if (a.tick, a.origin, a.due) != (b.tick, b.origin, b.due):
                    raise AssertionError("inconsistent geometry")
                count += 2
    return count


def strip(phase):
    """One 128-cell retained suffix of the empty-data reference."""
    h = "".join(program(Program(("",))).rules)
    d = 128-len(h)
    return (int(h[::-1], 2) << d) | sum(((COLUMNS[i] >> phase) & 1) << (d-1-i)
                                      for i in range(d))


def native_input(ticks=1 << 32, steps=32):
    args = [ticks, steps]
    for phase in (4, 0, 1, 2):
        x = strip(phase)
        args.extend((x % (1 << 64), x >> 64))
    return " ".join(map(str, args))+"\n"


def retained(text):
    """Use only the phase-four lane. The spare native lanes are controls."""
    p = Program(("",))
    if stride(p) != 1 << 32:
        raise AssertionError("unexpected stride")
    matrix = [list(map(int, s.split())) for s in text.splitlines()]
    if len(matrix) != 33 or any(len(r) != 8 for r in matrix):
        raise ValueError("incomplete retained period")
    rows = [r[0] | (r[1] << 64) for r in matrix]
    if rows[0] != strip(4):
        raise AssertionError("wrong reference")
    bias = 0
    for k in range(4):
        half = 2 << k
        tap = (rows[0] ^ rows[half]).bit_length()-1
        if not 0 <= tap < 75 or rows[2*half] >> tap != rows[0] >> tap:
            raise AssertionError("missing tap or return")
        if any((rows[u] ^ rows[u+half]) >> tap != 1 for u in range(half)):
            raise AssertionError("incorrect half-period flip")
        if (rows[bias+(1 << k)] >> tap) & 1 == 0:
            bias += half
    contacts = []
    for b in (0, 1):
        launch = check(p, "", b)
        start = bias+age(0, request(p, "", b))
        t = start+launch.tick//stride(p)
        initial, final = rows[start % 32] >> tap, rows[t % 32] >> tap
        if final & 1 != b:
            raise AssertionError("wrong raw flag")
        contacts.append((initial, final))
    if any((a ^ b) != 1 for a, b in zip(*contacts)):
        raise AssertionError("suffixes differ above the contact")
    return tap-75, tuple(contacts)


def independent(binary_path):
    """Verify the native time convention using two independent runners."""
    ticks = 2048
    text = check_output([Path(binary_path).resolve()], text=True, input=native_input(ticks, 1))
    final = list(map(int, text.splitlines()[-1].split()))
    x = strip(4)
    if (final[0] | (final[1] << 64)) != evolve(x, ticks):
        raise AssertionError("native strip dynamics")
    if EXE.is_file():
        mode, (word,) = sample(Row(f"{x:0128b}"[::-1]), [(ticks, ticks, 128)])
        if int(word[::-1], 2) != evolve(x, ticks):
            raise AssertionError("independent strip dynamics")
        return mode
    return "python"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    print("source runs", exhaustive())
    for x in (0, 1):
        print("arbitrary source", x, check(Program(("110", "01", "")), "101", x))
    if args.native:
        print("independent prefix", independent(args.native))
        data = check_output([Path(args.native).resolve()], text=True, input=native_input())
        ray, branches = retained(data)
        for b, (a, c) in enumerate(branches):
            print("empty source", b, ray, a, c, "relay", replay(c),
                  "diagnostic", replay(c, edit=True))
