"""Retimed physical heads and the fixed one/eleven zeros/one word.

The large compiled replay is a finite source check. The independent
ordinary-tick run is an unmounted, five-rule example of the physical
retiming and rank reader. Infinite and mounted claims use Lean.
"""

from dataclasses import dataclass
from itertools import product

from research.compass.tally.compass_tally import evolve
from research.copper_guard.fork import copper_guard_fork as fork
from research.copper_guard.sentinel import copper_guard_sentinel as sentinel
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, binary, words

WORD = "1"+"0"*11+"1"


def bars(w):
    return "".join(b+"1" for b in binary(w))


def table(p):
    return Program(tuple(v for r in p.rules for v in ("", bars(r))))


def compiled(p, w):
    q = sentinel.program(table(p))
    v = sentinel.guard("1"+bars(w))
    return fork.program(q), fork.request(q, v, 1), 3*(2+len(v)*fork.span(q))


@dataclass(frozen=True)
class Trace:
    first: int
    heads: str
    terminal: bool


def replay(p, w, steps=6):
    """Check the whole prefix through the marked boundary at step 'steps'."""
    states = list(p.states(w, steps))
    q, v, first = compiled(p, w)
    final = first+48*(len(states)-1)+24
    heads = []
    for j, (phase, tape) in enumerate(q.states(v, final)):
        if j >= first:
            i, r = divmod(j-first, 48)
            a, y = states[i]
            if r in (0, 24):
                payload = ("1" if r == 0 else "")+bars(y)
                if (phase, tape) != (6+48*a+r, fork.encode(sentinel.guard(payload))):
                    raise AssertionError("lost source state")
        heads.append(tape[:1] or "1")
    if j != final or bool(tape) != bool(states[-1][1]):
        raise AssertionError("wrong marked stop")
    text = "".join(heads)
    pairs = [k for k in range(12, len(text)) if text[k] == text[k-12] == "1"]
    if pairs != ([] if tape else [j]):
        raise AssertionError("wrong pair of highs")
    if not tape and not text.endswith(WORD):
        raise AssertionError("nonzero inside word")
    return Trace(first, text, not tape)


def exhaustive():
    cases = stops = commands = 0
    for m in (1, 2):
        for rules in product(words(2), repeat=m):
            for w in words(3):
                r = replay(Program(rules), w)
                cases += 1
                stops += r.terminal
                commands += len(r.heads)
    return cases, stops, commands


def decode(body):
    bits = []
    while body:
        b = 1 - body % 2
        bits.append(str(b))
        body = (body-1-b)//2
    return "".join(bits)


def direct(*, native=False):
    """Independent bounded moving-strip test of the retimed parser.

    The only nonempty appendant is 00001 in slot 1. Its physical
    header returns after eight ticks. Input 01 regenerates in five steps.
    All retained bits below it start blank. No source state is
    supplied to the row decoder. The observed period range bounds
    this small test, never the theorem.
    """
    p = Program(("", "00001", "", "", ""))
    word = WORD[:-1]
    width, end = 128, 1 << 16
    period = 8
    x = 1 << (width-1)
    film = [x]
    for _ in range(end):
        x = evolve(x, period)
        film.append(x)
    if film[1] >> (width-5) != 16:
        raise AssertionError("header period")
    taps = []
    samples = {0, end}
    for j in range(16):
        half = 1 << j
        tap = (film[half] ^ film[0]).bit_length()-1
        if not 0 <= tap < (taps[-1] if taps else width-1):
            raise AssertionError("invalid tap")
        if any((film[t+half] ^ film[t]) >> tap != 1 for t in range(end+1-half)):
            raise AssertionError("wrong moving strip antiperiod")
        taps.append(tap)
        samples.add(half)

    # Sweep polarities using the clock alone, before consulting the states.
    bias = [0]
    for k in range(14):
        anchor = bias[-1]+(1 << k)
        samples.add(anchor)
        delta = 0 if film[anchor] & (1 << taps[k+1]) else 2 << k
        bias.append(bias[-1]+delta)

    def read(row):
        ranks = [j for j in range(13) if
                 (row ^ film[bias[j+1]+age(j, "")]) >> (taps[j+1]+1) == 0]
        if len(ranks) != 1:
            raise AssertionError("ambiguous rank")
        k = ranks[0]
        head = (row >> taps[k+1]) & 1
        # Recover the 16 low digits by comparing one tap at a time.
        n = 0
        for i, tap in enumerate(taps):
            if (row ^ film[n]) & (1 << tap):
                n += 1 << i
        if n < bias[k+1]+age(k, ""):
            raise AssertionError("age below the least legal word")
        v = decode((((n-bias[k+1]) >> k)-5)//2)
        return k, head, n, v

    results = []
    for start in (word, "0"*12, "01"):
        t = bias[1]+age(0, start)
        history, times = [], []
        for j, (phase, y) in enumerate(p.states(start, 11 if start == "01" else 12)):
            k, bit, n, v = read(film[t])
            if (k, bit, n, v) != (j, int(y[:1] or "1"), t, y):
                raise AssertionError("physical parse mismatch")
            samples.add(t)
            times.append(t)
            history.append(str(bit))
            if not v:
                break
            out = p.rules[phase] if bit else ""
            wait = ((1 if bit else 3) << k)+((age(0, out)-5) << (k+len(v)))
            t += wait+bias[k+2]-bias[k+1]
        if start == "01":
            if len(history) != 12 or "".join(history) != "010000100001":
                raise AssertionError("bad regenerating trajectory")
            states = list(p.states(start, 10))
            if not states[0] == states[5] == states[10]:
                raise AssertionError("source did not regenerate")
        elif len(history) != 13 or v:
            raise AssertionError("missed terminal")
        results.append(("".join(history), tuple(times)))
    if results[0][0] != WORD or results[1][0] != "0"*12+"1":
        raise AssertionError("wrong raw word")
    name = "integer"
    if native:
        if not EXE.is_file():
            raise RuntimeError("build orbit_fast for the native replay")
        ticks = sorted(samples)
        name, rows = sample(Row("1"), [(t*period, t*period-width+1, width) for t in ticks])
        if any(int(s[::-1], 2) != film[t] for s, t in zip(rows, ticks)):
            raise AssertionError("native light-cone mismatch")
    return name, len(samples), tuple(results)


if __name__ == "__main__":
    print("compiled cases, first stops, heads", exhaustive())
    print("small direct example", direct(native=EXE.is_file()))
