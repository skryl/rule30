"""Four shared launch schedules, two literal pins and one Rule 30 receiver.

The physical replay starts at the contact cone. The huge initial
return and the absence of earlier reports are proved in Lean.
"""
from research.copper.loop.copper_loop import placement
from research.copper.pad.copper_pad import PROGRAM
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import ANCHOR, STAMP, wall
from research.general.rule30.rule30 import Row


def source(n, a, b):
    """Run the source through exhaustion or a productive cycle."""
    if n < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected nonnegative index and two bits")
    r = 2*(n+1)
    k = 5+2*r
    word = "0101" + "10"*r + "0" + str(int(a)) + str(int(b))
    states = list(PROGRAM.states(word, k+3*r+10))
    times = [0]
    writes = []
    guards = []
    for i, (phase, tape) in enumerate(states):
        if phase and tape[2:8] == "001010" and tape[:2] != "11":
            guards.append(i)
        if i >= k:
            continue
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        if emit:
            writes.append((i, emit))
        value = {"": 0, "10": 4, "0": 1}[emit]
        cost = ((1 if high else 3) << i) + (value << (i+1+len(tape)))
        times.append(times[-1] + cost)
    if writes != [(1, "0"), (3, "0")] + [(i, "10") for i in range(4, k-1, 2)]:
        raise AssertionError("incorrect preamble or writes")
    if states[k] != (1, word[-2:] + "00" + "10"*r):
        raise AssertionError("wrong generated suffix")
    if a and b:
        if guards or states[-1] != states[-3] or states[-1][1] not in ("10", "010"):
            raise AssertionError("missing productive pair cycle")
    else:
        if guards[:1] != [k] or states[-1][1] or len(states) != k+5+3*r+a+3*b:
            raise AssertionError("wrong guard or exhaustion")
    elapsed = times[-1]
    if elapsed % 2 != 1 or elapsed != age(k, states[k][1])-age(0, word):
        raise AssertionError("clock disagreement")
    # Independent of Lean's bit-by-bit recurrence for the odd stride.
    modulus = 1 << (k+301)
    stride = (-pow(elapsed, -1, modulus)) % modulus
    if (1 + stride*elapsed) % modulus:
        raise AssertionError("contact is not a whole return")
    return word, times, stride


def tail_at(k, backend="auto"):
    """Actual eastern extension at interface age one tick before Loop."""
    tap, shift, direct, _ = placement(k, backend)
    _, (tail,) = sample(ANCHOR, [(30-tap+shift, 31+shift, -tap)], backend)
    if tail.startswith("1") != direct:
        raise AssertionError("bad anchor position")
    return tail


def replay(a, b, tail, backend="auto", *, retarget=None):
    """Ordinary evolution from contact, with optional diagnostic changes."""
    if a not in (0, 1) or b not in (0, 1) or not tail.startswith(("1", "0000")):
        raise ValueError("expected two bits and a permitted eastern extension")
    u, v = (a, b) if retarget is None else retarget
    if u not in (0, 1) or v not in (0, 1):
        raise ValueError("invalid new contacts")
    key = 0x018b50c7 | (a << 30) | ((1-b) << 28)
    row = Row(f"{key:031b}"[::-1] + tail, 1, wall(PHASE), "0")
    changes = [(0, j) for j, d in ((31, a != u), (29, b != v)) if d]
    mode, rows = sample(row, [(t, -170, 202) for t in range(207)], backend,
                        flips=changes)
    if (int(rows[0][201]), int(rows[0][199])) != (a, 1-b):
        raise AssertionError("wrong contact positions")
    first = next((t for t, s in enumerate(rows) if s.startswith(STAMP)), None)
    if first != (None if u and v else 72):
        raise AssertionError("unexpected report")
    if u and v:
        if int(rows[42][171:182][::-1], 2) not in LOCKS[(PHASE+42) % 13]:
            raise AssertionError("missing quiet lock")
        if any(s[170:172] == "01" for s in rows):
            raise AssertionError("unexpected station hit")
    return mode, key, first


if __name__ == "__main__":
    for a in (0, 1):
        for b in (0, 1):
            word, times, stride = source(0, a, b)
            mode, key, first = replay(a, b, tail_at(len(times)-1))
            print(word, "strobes", times[-1], "stride", stride, mode, hex(key), first)
