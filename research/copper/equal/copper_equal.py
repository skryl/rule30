"""Equal-length writers and a single input site.

The native and Python CA checks begin at the terminal contact cone.
Real family members start at K=301. Their long return is proved in Lean.
"""
from research.copper.loop.copper_loop import placement
from research.copper.pad.copper_pad import PROGRAM, predecessor
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import STAMP, wall
from research.general.rule30.rule30 import Row


def source(n, b):
    """Accumulate every Binary command cost through the generated tape."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative index and a bit")
    r = 149+n
    word = "0" + str(int(b)) + "10"*r + "0"
    k = len(word)
    states = list(PROGRAM.states(word, k + 3*r + 4))
    elapsed = 0
    times = []
    pairs = []
    for i, (phase, tape) in enumerate(states[:k]):
        times.append(3*elapsed)
        if phase and tape.startswith("101"):
            raise AssertionError("premature guard")
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        if emit == "10":
            pairs.append(i)
        value = {"": 0, "10": 4, "0": 1}[emit]
        elapsed += ((1 if high else 3) << i) + (value << (i+1+len(tape)))
    if pairs != list(range(2, k-1, 2)):
        raise AssertionError("wrong pair writes")
    if states[2][1] != "10"*r + "0"*(1+b):
        raise AssertionError("conditional zero")
    if states[k] != (1, "0"*b + "10"*r):
        raise AssertionError("generated tape")
    if elapsed != age(k, states[k][1]) - age(0, word):
        raise AssertionError("age mismatch")
    if b:
        if states[k+1] != (0, "10"*r) or states[k+1] != states[k+3]:
            raise AssertionError("failed recurrence")
        mark = ((1 << (2*k))-1)//3
        if (age(0, word)+mark) % 8 != 4:
            raise AssertionError("quiet age")
    elif len(states) != k+3*r+1 or states[-1][1]:
        raise AssertionError("failed exhaustion")
    return word, times[1], times[2], 3*elapsed


def contact(b, direct, tail):
    """From the exact strip at T+1 recover the physical branch at T."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    seed = STOCK if direct else 0x08e86cc7
    target = wall(PHASE)[:269][::-1] + f"{seed | b << 30:031b}"[::-1] + tail
    bits = predecessor(list(map(int, target)))
    if bits[299] != b ^ direct or bits[300] != direct:
        raise AssertionError("incorrect tap polarity")
    return Row("".join(map(str, bits)), -269)


def replay(b, direct, tail, backend="auto", *, veto=False):
    """The separate veto flips only the rank K+1 tap at T, before normalization."""
    if veto and b:
        raise ValueError("expected the active branch for the veto")
    queries = [(t, -170, 201) for t in range(270)]
    queries.insert(2, (1, 1, 31))
    row = contact(b, direct, tail)
    mode, rows = sample(row, queries, backend, flip=(0, 30) if veto else None)
    value = int(rows.pop(2)[::-1], 2)
    expected = (STOCK if direct else 0x08e86cc7) | ((b or veto) << 30)
    if veto and not direct:
        expected = 0x78e86cc7
    if value != expected:
        raise AssertionError("incorrect normalization")
    first = next((t for t, s in enumerate(rows[:74]) if s.startswith(STAMP)), None)
    if first != (None if b or veto else 73):
        raise AssertionError("wrong first report")
    if b or veto:
        delay = 42 if direct else 94
        if int(rows[1+delay][171:182][::-1], 2) not in LOCKS[(PHASE+delay) % 13]:
            raise AssertionError("missing quiet lock")
        if any(s[170:172] == "01" for s in rows[1:]):
            raise AssertionError("unexpected station hit")
    return mode, value, first


if __name__ == "__main__":
    for bit in (0, 1):
        x, t, u, v = source(0, bit)
        print("b", bit, "length", len(x), "first choice", t, "next", u, "generated", v)
    for k in (3, 5):
        tap, shift, direct, tail = placement(k)
        print("small tap", k, tap, shift, replay(0, direct, tail))
    print("fallback veto", replay(0, False, "0"*79, veto=True))
