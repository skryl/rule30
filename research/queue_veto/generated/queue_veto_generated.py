"""Recheck the source, reference tap and generated-head response.

The anchor and the finite receiver cones can be replayed. The physical
approach of at least 2**304-7 ticks is covered by the Lean proof alone.
"""
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET


PROGRAM = Program(("100", "0"*300, ""))


def wall(p):
    return "".join(str(v >> p & 1) for v in COLUMNS)


STAMP = wall(11)[:171][::-1] + f"{PACKET:016b}"[::-1]
ANCHOR = Row("0", 1, wall(1), "0")


def source(n, b):
    """Replay the actual cyclic tag commands, summing Binary move costs."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative index and a bit")
    word = str(int(b)) + "1" + "0"*(3*n) + "1"
    k = len(word)
    states = list(PROGRAM.states(word, k+306))
    elapsed = 0
    for i, (phase, tape) in enumerate(states[:k]):
        if "1" not in tape:
            raise AssertionError("premature drain")
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        body = sum((1+int(x)) << j for j, x in enumerate(emit))
        elapsed += ((1 if high else 3) << i) + (body << (i+1+len(tape)))
    if states[k] != (0, ("100" if b else "") + "0"*300):
        raise AssertionError("generated tape")
    if b:
        if states[k+303] != (0, "100") or states[k+306] != states[k+303]:
            raise AssertionError("failed recurrence")
    elif states[-1] != (0, "") or len(states) != k+301:
        raise AssertionError("failed exhaustion")
    return word, elapsed


def plate(k, b, backend="auto"):
    """Build a contact row from the anchor's actual rank k+1 tap."""
    if k < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative command count and a bit")
    power = 1 << (k+1)
    size = 2*power+533
    _, (a, c) = sample(ANCHOR, [(0, -size, size+1),
                                 (power, -size+power, size+1)], backend)
    tap = max(i-size for i, (u, v) in enumerate(zip(a, c)) if u != v)
    delay = 31-tap
    _, (tail,) = sample(ANCHOR, [(delay, 32, -tap)], backend)
    bits = f"{STOCK | b << 30:031b}"[::-1]
    return tap, Row(bits+tail, 1, wall(PHASE), "0")


def replay(n, b, backend="auto", *, veto=False):
    """The optional veto is applied to a separate copy after tick zero."""
    word, elapsed = source(n, b)
    tap, row = plate(len(word), b, backend)
    if veto and b:
        raise ValueError("the veto applies to a generated zero")
    queries = [(t, -170, 225) for t in range(269)]
    mode, rows = sample(row, queries, backend, flip=(0, 31) if veto else None)
    first = next((t for t, r in enumerate(rows) if r.startswith(STAMP)), None)
    if b or veto:
        lock = int(rows[42][171:182][::-1], 2)
        if lock not in LOCKS[(PHASE+42) % 13]:
            raise AssertionError("missing quiet lock on reference plate")
    return mode, (elapsed, tap, rows[7][194:209], first)


if __name__ == "__main__":
    for index in range(3):
        for bit, edit in [(0, False), (1, False), (0, True)]:
            print(index, bit, edit, replay(index, bit, veto=edit))
