"""A common one-bit installation for an unbounded family of append delays.

Replay the complete finite station cone from T-35 to T+72. The preceding
power-of-two return and the all-time negative are proved in Lean. No
exponentially long initial patch is allocated here.
"""
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET

PROGRAM = Program(("10", "0"))
PATTERN = "011011011"


def source(n, b):
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative length index and a bit")
    pads = 104 + 2*n
    word = "1" + str(b) + "0"*pads
    states = list(PROGRAM.states(word, pads+8))
    if states[1] != (1, word[1:]+"10"):
        raise AssertionError("first append")
    if states[pads+2] != (0, "100" if b else "10"):
        raise AssertionError("wrong generated tape")
    if bool(b) != (not states[-1][1]):
        raise AssertionError("wrong outcome")
    if not b and states[pads+2] != states[pads+4]:
        raise AssertionError("silent branch did not recur")
    return word, 1+(1 << (pads+5))


def predecessor(bits):
    """Right-bounded inverse. The returned interval is one site west."""
    a = c = 0
    out = []
    for h in reversed(bits):
        a, c = h ^ (a | c), a
        out.append(a)
    return out[::-1]


def penultimate(b):
    """At T-1 the two actual rows differ at site 30 on [-73, infinity)."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    lower = [COLUMNS[k] >> PHASE & 1 for k in range(72, -1, -1)]
    initial = predecessor(lower + [(STOCK | (17 << 30)) >> i & 1 for i in range(35)])
    if initial[30+73] != 0:
        raise AssertionError("quiet pin")
    initial[30+73] = b
    return initial


def fragment(b):
    """Project the last 35 precontact ticks and the 72-tick relay."""
    bits = penultimate(b)
    for _ in range(34):
        bits = predecessor(bits)
    return Row("".join(map(str, bits)), -107)


def replay(b, backend="auto", *, veto=False):
    """The optional edit is a separate contact-time diagnostic."""
    if veto and not b:
        raise ValueError("the diagnostic restores high on the active branch")
    queries = [(0, -35, 36), (34, 30, 5), (35, 31, 1), (107, 1, 16)]
    queries.extend((t, 0, 9) for t in range(108))
    queries.sort()
    mode, words = sample(fragment(b), queries, backend, flip=(35, 31) if veto else None)
    data = dict(zip(queries, words))
    key = int(data[0, -35, 36][::-1], 2)
    if int(data[34, 30, 5][::-1], 2) != 30+b or data[35, 31, 1] != str(1-b):
        raise AssertionError("pin mismatch")
    first = next((t-35 for t in range(108) if data[t, 0, 9] == PATTERN), None)
    if first != (72 if b and not veto else None):
        raise AssertionError(first)
    if first is not None and int(data[107, 1, 16][::-1], 2) != PACKET:
        raise AssertionError("packet mismatch")
    return mode, key, first


if __name__ == "__main__":
    for bit in (0, 1):
        tape, when = source(0, bit)
        mode, key, delay = replay(bit)
        print(mode, len(tape), bit, "T", when, hex(key), "first in cone", delay)
    print("contact veto", replay(1, veto=True))
