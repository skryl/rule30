"""Cyclic tag writes, one-pin sender, and station replay.

The actual first positive read is at command K >= 302. Reference tap
searches below use much smaller K. The proof that both computations
meet on one orbit for every family member is in CopperLoopResult.
"""
from research.copper.pad.copper_pad import predecessor
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import ANCHOR, STAMP, plate, wall
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("", "10"))


def source(n, b):
    """Replay through the generated tape and check every write cost."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative index and a bit")
    r = 149+n
    k = 4 + 2*r
    word = "100" + "10"*r + "0"*(1+b)
    states = list(PROGRAM.states(word, k+2*r+4))
    elapsed = 0
    writes = []
    for i, (phase, tape) in enumerate(states[:k]):
        if not phase and tape.startswith("101"):
            raise AssertionError("premature guard")
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        if emit:
            writes.append(i)
        elapsed += ((1 if high else 3) << i) + ((4 if emit else 0) << (i+1+len(tape)))
    if writes != list(range(3, k-1, 2)):
        raise AssertionError("writer positions")
    if states[k] != (0, "0"*b + "10"*r):
        raise AssertionError("generated tape")
    if elapsed != age(k, states[k][1]) - age(0, word):
        raise AssertionError("age mismatch")
    if b:
        if states[k+1] != (1, "10"*r) or states[k+1] != states[k+3]:
            raise AssertionError("failed recurrence")
        alt = "01" + "10"*(r-1)
        if 3*(age(k, alt) - age(0, word)) != (1 << (2*k-1)) + 1:
            raise AssertionError("wrong quiet parse")
    elif states[-1] != (0, "") or len(states) != k+2*r+1:
        raise AssertionError("failed exhaustion")
    return word, len(writes), 3*elapsed


def placement(k, backend="auto"):
    """Translate a real reference at a small illustrative command index."""
    if k < 0:
        raise ValueError("negative tap")
    tap = plate(k, 1, backend)[0]
    delay = 31-tap
    tests = [(delay-1+d, 31+d, 1) for d in range(41)]
    _, digits = sample(ANCHOR, tests, backend)
    shift = digits.index("1") if "1" in digits else 0
    _, (tail,) = sample(ANCHOR, [(delay+shift, 32+shift, -tap)], backend)
    return tap, shift, digits[shift] == "1", tail


def prior(b, direct, tail):
    """Invert the quiet target once. Flip only site 30 for a true report."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    quiet = STOCK | (1 << 30) if direct else 0x78e86cc7
    target = wall(PHASE)[:269][::-1] + f"{quiet:031b}"[::-1] + tail
    bits = predecessor(list(map(int, target)))
    if bool(bits[300]) != direct:
        raise AssertionError("wrong contact neighborhood")
    bits[299] ^= 1-b
    return Row("".join(map(str, bits)), -269)


def replay(b, direct, tail, backend="auto", *, veto=False):
    """Replay from T-1. Apply the optional edit to an isolated copy at T."""
    if veto and b:
        raise ValueError("the veto applies to the active branch")
    queries = [(t, -170, 201) for t in range(270)]
    queries.insert(2, (1, 1, 31))
    mode, rows = sample(prior(b, direct, tail), queries, backend, flip=(1, 31) if veto else None)
    value = int(rows.pop(2)[::-1], 2)
    expected = ((STOCK | b << 30) if direct else (0x78e86cc7 if b else 0x08e86cc7))
    if value != expected:
        raise AssertionError("wrong plate")
    first = next((t-1 for t, row in enumerate(rows[:74]) if row.startswith(STAMP)), None)
    if first != (None if b or veto else 72):
        raise AssertionError("wrong first report")
    if b or veto:
        delay = 42 if direct else 94
        if int(rows[1+delay][171:182][::-1], 2) not in LOCKS[(PHASE+delay) % 13]:
            raise AssertionError("missing lock")
        if any(row[170:172] == "01" for row in rows[1:]):
            raise AssertionError("unexpected station hit")
    return mode, value, first


if __name__ == "__main__":
    for bit in (0, 1):
        word, writes, ticks = source(0, bit)
        print("b", bit, "length", len(word), "writes", writes, "contact time", ticks)
    for j in range(6):
        address, offset, direct, tail = placement(j)
        print("small tap", j, address, offset, replay(0, direct, tail))
    print("zero cone", replay(0, False, "0"*79))
