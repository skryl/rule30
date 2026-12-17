"""Guarded cyclic tags and deceptive empty contacts.

The compiled replay checks source transitions and exact binary ages.
The direct Rule 30 replay uses a *smaller unmounted* guarded echo
program (header 01, strobe 2) so every tick and tap fits locally.
It does not simulate the astronomical mounted fork in ordinary ticks.
"""

from bisect import bisect_left
from dataclasses import dataclass
from itertools import product

from research.compass.tally.compass_tally import evolve
from research.copper_guard.fork import copper_guard_fork as fork
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, binary, words


def guard(w):
    return "".join("0"+b for b in binary(w))


def program(p):
    return Program(tuple(x for r in p.rules for x in ("", guard(r))))


@dataclass(frozen=True)
class Contact:
    command: int
    reference: int
    mirage: int
    strobe: int
    inside: int | None
    tape: str


def replay(p, w, steps=8):
    """Replay both compilers. Record which genuine Move contains each fake."""
    q, v = program(p), guard(w)
    source = list(p.states(w, steps))
    paired = list(q.states(v, 2*steps))
    start = 3*(2+len(v)*fork.span(q))
    word = fork.request(q, v, 1)
    compiled = fork.program(q)
    installed = list(compiled.states(word, start+24*steps))
    initial = age(0, word)
    dates = [0]
    emitted = [age(0, rule)-5 for rule in compiled.rules]
    for k, (a, y) in enumerate(installed[:-1]):
        wait = 3 << k
        if y[0] == "1":
            wait = (1 << k)+(emitted[a] << (k+len(y)))
        dates.append(dates[-1]+wait)
    if len(dates) != start+24*(len(source)-1)+1 or dates[0] != 0:
        raise AssertionError("wrong compiled length")
    if any(u >= z for u, z in zip(dates, dates[1:])):
        raise AssertionError("non-increasing visit")
    contacts = []
    for i, (phase, tape) in enumerate(source):
        j = start+24*i
        if paired[2*i] != (2*phase, guard(tape)):
            raise AssertionError("bad guard")
        if installed[j] != (6+24*phase, fork.encode(guard(tape))):
            raise AssertionError("bad mounted source correspondence")
        unit = 1 << j
        ref = unit-initial
        fake = age(j, "")-initial
        u = dates[j]
        if initial+u != age(j, installed[j][1]):
            raise AssertionError("inconsistent accumulated wait")
        if not 0 <= ref < fake <= u or (fake-ref) != 4*unit:
            raise AssertionError("bad contact order")
        if (u-ref) % (4*unit) != (2*unit if tape else 0):
            raise AssertionError("wrong reading relative to reference")
        k = None
        if tape:
            k = bisect_left(dates, fake)-1
            if not 0 <= k < j or not dates[k] < fake < dates[k+1]:
                raise AssertionError("fake coincides with a visit")
            if j+1 < len(dates) and dates[j+1] != u+3*unit:
                raise AssertionError("wrong zero-pop duration")
        elif fake != u:
            raise AssertionError("missing true empty")
        contacts.append(Contact(j, ref, fake, u, k, tape))
    return contacts


def exhaustive():
    return sum(len(replay(Program(rules), w))
               for size in (1, 2) for rules in product(words(2), repeat=size)
               for w in words(3))


def direct(*, native=False):
    """Exact moving strip of the smaller echo, all ordinary ticks to 65536.

    Bits above the retained interval remain blank by the moving update.
    Check least periods, genuine contacts and empty impostors. Independently
    sample the finite light cones at the relevant dates via orbit_fast.
    """
    p = program(Program(("1",)))
    w = guard("1")
    P, E, width, end = 2, age(0, w), 96, 65536
    row = Row("".join(p.rules))
    x = int(row.data[::-1], 2) << width
    film = [x]
    for _ in range(end):
        x = evolve(x, 1)
        film.append(x)
    samples = {0, end}
    taps = []
    for j in range(15):
        h = P << j
        tap = (film[h] ^ film[0]).bit_length()-1
        if not 0 <= tap < (taps[-1] if taps else width):
            raise AssertionError("tap out of range")
        if any((film[t+h] ^ film[t]) >> tap != 1 for t in range(end+1-h)):
            raise AssertionError("single-tap antiperiod or upper strip failed")
        taps.append(tap)
        samples.update((h, 2*h))
    states = list(p.states(w, 10))
    visits = [age(j, y)-E for j, (_, y) in enumerate(states)]
    contacts = []
    for i in range(2, 6):
        j = 2*i
        ref = (1 << j)-E
        fake, u = age(j, "")-E, visits[j]
        if not visits[j-1] < fake < u:
            raise AssertionError("fake outside the rewriting move")
        def bit(n):
            return (film[P*n] >> taps[j+1]) & 1
        if bit(u) == bit(ref) or bit(fake) != bit(ref):
            raise AssertionError("on-orbit report mismatch")
        for n in (u, fake):
            k = n+(bit(ref) << (j+1))
            if bit(k) != int(n == u):
                raise AssertionError("wrong orientation")
            samples.update((P*ref, P*n, P*k))
        contacts.append((j, fake, u))
    # For j=4 both full parser precisions are 4+max(7,len(tape))+3.
    j, fake, u = contacts[0]
    precision = j+(E.bit_length()-1+j)+3
    for y, expected in (("", fake), (w, u)):
        # The offset reference of Clock.test is congruent to this date.
        date = (age(j, y)-E) % (1 << precision)
        upper = film[P*date] >> (taps[precision]+1)
        if [n for n in (fake, u) if film[P*n] >> (taps[precision]+1) == upper] != [expected]:
            raise AssertionError("incorrect parse")
    name = "integer"
    if native:
        if not EXE.is_file():
            raise RuntimeError("build orbit_fast for native cross-check")
        times = sorted(samples)
        name, rows = sample(row, [(t, t-width, width+2) for t in times])
        if any(int(s[::-1], 2) != film[t] for s, t in zip(rows, times)):
            raise AssertionError("native Rule 30 replay mismatch")
    return name, len(samples), tuple(contacts)


if __name__ == "__main__":
    print("compiled contacts", exhaustive())
    print("unmounted replay", direct(native=EXE.is_file()))
