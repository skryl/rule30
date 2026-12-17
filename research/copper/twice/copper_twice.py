"""Read a generated one after two writes, with a stationary nine-cell report.

Only finite terminal cones are replayed. Information about the common
long return and all-time behavior comes from the CopperTwice Lean proofs.
"""
from research.copper.pad.copper_pad import PATTERN, predecessor
from research.coupler.overview.coupler import PHASE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

PERIOD = 1 << 112
TARGET = 0x25d810d0c7


def age(step, word):
    body = sum((1 + int(x)) << i for i, x in enumerate(word))
    return (2 * body + 5) << step


def source(m, b):
    """Return the genuine fourth tape and its strobe count from launch."""
    if m < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative index and a bit")
    width = 2 + 2*m
    block = "1" + "0"*(width-1)
    word = "101" if b else "1010"
    states = list(Program((block, "")).states(word, 4+2*width))
    if states[3] != (1, word[3:] + block*2):
        raise AssertionError("expected two writes")
    if b:
        if len(states) != 4+2*width or states[-1][1]:
            raise AssertionError("wrong drain")
    elif states[4] != (0, block*2) or states[-1] != states[4]:
        raise AssertionError("productive cycle failed")
    tape = states[3][1]
    return tape, age(3, tape) - age(0, word)


def short_stride(k):
    if k < 0:
        raise ValueError("expected a nonnegative index")
    return 2556931685622890946980274627380289 + PERIOD*13*k


def prior(b):
    """The actual common suffix from site -83 at T-11, except for site 20."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    bits = [COLUMNS[k] >> PHASE & 1 for k in range(72, -1, -1)]
    bits.extend(TARGET >> i & 1 for i in range(38))
    for _ in range(11):
        bits = predecessor(bits)
    if bits[103]:
        raise AssertionError("unexpected quiet pin")
    bits[103] = b
    return bits


def replay(b, backend="auto", *, lead=38, veto=False):
    """Sample T-lead to T+72. The optional contact edit is diagnostic."""
    if lead not in (11, 38) or (veto and not b):
        raise ValueError("expected an 11 or 38 tick lead and a valid edit")
    bits = prior(b)
    for _ in range(lead-11):
        bits = predecessor(bits)
    row = Row("".join(map(str, bits)), -72-lead)
    queries = [(0, -lead, 39), (lead-11, 20, 8), (lead, 31, 1), (lead+72, 0, 17)]
    queries.extend((t, 0, 9) for t in range(lead+73))
    queries.sort()
    mode, words = sample(row, queries, backend, flip=(lead, 31) if veto else None)
    data = dict(zip(queries, words))
    key = int(data[0, -lead, 39][::-1], 2)
    if int(data[lead-11, 20, 8][::-1], 2) != 0xf0+b or data[lead, 31, 1] != str(1-b):
        raise AssertionError("pin mismatch")
    hits = [t-lead for t in range(lead+73) if data[t, 0, 9] == PATTERN]
    if hits != ([72] if b and not veto else []):
        raise AssertionError(hits)
    if hits and int(data[lead+72, 0, 17][::-1], 2) != 0xbdb6:
        raise AssertionError("unexpected output neighborhood")
    return mode, key, hits


if __name__ == "__main__":
    for bit in (0, 1):
        tape, strobes = source(0, bit)
        print("b", bit, "tape", tape, "fourth strobe", strobes, "cone", replay(bit))
    print("diagnostic", replay(1, veto=True))
