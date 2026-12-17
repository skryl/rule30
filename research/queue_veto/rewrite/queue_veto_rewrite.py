"""Replay the repeating source, tap search and final approach of the stamp.

The finite cones start at entry. Lean covers the earlier approach from
the finite patch and all future ticks of the recurring branch.
"""
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import cone, sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import STAMP, wall
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("101", "000"))
ANCHOR = Row("101", -2, wall(9), "0")
GUARD = "0001010"


def source(n, b):
    """Sum the cost at each step, including all successive appends."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative index and a bit")
    m = n+2
    word = str(int(b)) + "11"*m + "0"
    k = len(word)
    cycle_start = k+3+6*m+6*(m+1)
    period = 12*(m+1)
    states = list(PROGRAM.states(word, cycle_start+period))
    elapsed = writes = 0
    for i, (phase, tape) in enumerate(states[:k]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        writes += bool(emit)
        body = sum((1+int(x)) << j for j, x in enumerate(emit))
        elapsed += ((1 if high else 3) << i) + (body << (i+1+len(tape)))
    if writes != 2*m+b or states[k] != (0, ("101" if b else "") + "000101"*m):
        raise AssertionError("append pass")
    first = next((i for i, (p, w) in enumerate(states)
                  if p == 0 and w.startswith(GUARD)), None)
    if b:
        if states[cycle_start] != (1, "000000101101"*(m+1)):
            raise AssertionError("recurring tape")
        if first is not None or states[-1] != states[cycle_start]:
            raise AssertionError("recurring guard or failed recurrence")
    elif first != k or states[-1] != (0, "") or len(states) != k+12*m+1:
        raise AssertionError("first guard or exhaustion")
    return k, writes, 2*elapsed, first


def reference(k, backend):
    """Rightmost discrepancy of the moving-frame comparison."""
    power = 2 << (k+1)
    size = 2*power+533
    _, (a, c) = sample(ANCHOR, [(0, -size, size+1),
                                 (power, -size+power, size+1)], backend)
    return max(i-size for i, (u, v) in enumerate(zip(a, c)) if u != v)


def plate(k, b, backend):
    tap = reference(k, backend)
    delay = 31-tap
    parity = delay % 2
    _, (tail,) = sample(ANCHOR, [(delay+parity, 32+parity, -tap)], backend)
    return tap, Row(f"{STOCK | b << 30:031b}"[::-1]+tail, 1, wall(PHASE), "0")


def rewind(row, delay):
    """One inverse step shifts the represented interval one site west."""
    lo = -170-268
    bits = list(map(int, cone(row, lo, delay+1)))
    for _ in range(delay):
        a = c = 0
        for i in range(len(bits)-1, -1, -1):
            a, c = bits[i] ^ (a | c), a
            bits[i] = a
    return Row("".join(map(str, bits)), lo-delay)


def replay(n, b, backend="auto", *, veto=False):
    """Replay the final approach and the following 268 ordinary ticks."""
    k, _, date, _ = source(n, 0)
    if b not in (0, 1) or (b and veto):
        raise ValueError("the veto applies to a generated zero")
    tap, target = plate(k, b, backend)
    delay = 31-tap
    parity = (date-delay) % 2
    start = rewind(target, delay)
    _, (top,) = sample(ANCHOR, [(parity, tap+1+parity, -tap)], backend)
    if cone(start, tap+1, 1) != top:
        raise AssertionError("misaligned approach")
    queries = [(t, -170, 202) for t in range(delay+269)]
    mode, rows = sample(start, queries, backend, flip=(delay, 31) if veto else None)
    if rows[delay] != cone(target, -170, 32):
        raise AssertionError("contact")
    first = next((t for t, r in enumerate(rows) if r.startswith(STAMP)), None)
    if b or veto:
        lock = int(rows[delay+42][171:182][::-1], 2)
        if lock not in LOCKS[(PHASE+42) % 13]:
            raise AssertionError("quiet lock")
    return mode, (tap, None if first is None else date-delay+first, rows)


if __name__ == "__main__":
    for index in range(3):
        for bit, edit in [(0, False), (1, False), (0, True)]:
            engine, (ray, alarm, _) = replay(index, bit, veto=edit)
            print(index, bit, edit, engine, source(index, bit), ray, alarm)
