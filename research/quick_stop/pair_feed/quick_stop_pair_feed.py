"""Four unedited Rule 30 orbits with independently set inputs and two writes.

Only bits 36 and 48 vary at initialization. The local tape decoder uses
one row. The physical report is a five-tick word at site 3.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.free.quick_stop_free import choose, install
from research.quick_stop.tandem.quick_stop_tandem import Trace, View, neutral, reports

BOTH = 0x949BE54CC61A5A8E
# For each delivery, first neutral entry in 11-tick beats after changing
# the left bit, right bit or both. Entries correspond to 11, 00 and 10.
SETTLE = {
    (1, 0, 44): (8, 29, 3),
    (1, 1, 44): (31, 21, 3),
    (0, 1, 88): (21, 4, 2),
    (1, 1, 88): (16, 25, 2),
}
REPLACEMENTS = {"11": (30,), "00": (34,), "10": (30, 34)}


def seed(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    return BOTH ^ ((1-a) << 35) ^ ((1-b) << 47)


def view(raw):
    """Decode the queue from sites 1 through 51 of one physical row."""
    if len(raw) != 51 or set(raw) - {"0", "1"}:
        raise ValueError("expected sites 1 through 51")
    x = [0] + list(map(int, raw))
    if not x[26] and x[27] != x[39]:
        length = 1
    elif not x[21] or x[31] == x[33]:
        length = 3 if x[37] and not x[42] else (4 if x[29] else 2)
    else:
        length = 5 if x[32] else 0
    front = x[38] ^ ((1-x[35]) & x[41] & (1-x[51]))
    enable = int(x[21] == x[35])
    slots = [
        front,
        (1-x[25]) & (x[26] ^ ((1-x[50]) | (x[32] ^ (x[30] | x[36])))),
        x[22] ^ x[43] ^ (x[47] | (x[34] ^ x[51])),
        x[25] ^ (x[30] | (x[46] & x[48])),
        x[34],
    ]
    return View("".join(map(str, slots[:length])), front, enable, choose(int(raw[20:27][::-1], 2)))


def observe(a, b, end, backend="auto", changes=()):
    engine, rows = sample(install(seed(a, b)), [(t, 1, 51) for t in range(end+1)],
                          backend, flips=changes)
    # The runner records the requested row immediately before any flips.
    for t, i in changes:
        raw = rows[t]
        rows[t] = raw[:i-1]+str(1-int(raw[i-1]))+raw[i:]
    return engine, rows


def replay(a, b, backend="auto"):
    """Step the source independently, checking each unedited sampled row."""
    engine, rows = observe(a, b, 320, backend)
    a, b = int(a), int(b)
    assert rows[0][35]+rows[0][47] == f"{a}{b}"
    tape, tapes, writes = f"0{a}0{b}0", [], []
    for j in range(10):
        t = 22*j
        current = view(rows[t])
        tapes.append(current.tape)
        assert current.tape == tape, (t, current.tape, tape)
        if not tape:
            assert current.delay == 2
            break
        assert current.delay == 0 and current.head == int(tape[0])
        write = j % 2 and tape[0] == "1"
        assert current.write == write
        if write:
            writes.append(t)
            assert rows[t+22][29]+rows[t+22][33] == "01"
        tape = tape[1:]+("01" if write else "")
    else:
        raise AssertionError("no empty queue")
    assert t == 22*(5+2*a+2*b)
    assert all(choose(int(rows[k][20:27][::-1], 2)) == 0 for k in range(0, t, 11))
    for tick, bit in ((22, a), (66, b)):
        assert int(rows[tick][37]) == view(rows[tick]).enable == bit
    assert rows[22][48] == rows[44][49] == rows[66][48] == str(b)
    assert rows[44][29]+rows[44][33]+rows[66][33] == f"{1-a}{a}{1-a}"
    assert rows[88][29]+rows[88][33]+rows[88][35] == f"0{b}{a}"
    total = f"{a+b:02b}"
    assert rows[44][35]+rows[44][47] == total
    assert rows[88][20]+rows[88][45] == total
    assert int(rows[t][20:27][::-1], 2) == (125 if a ^ b else 39)
    assert reports(rows) == (t+32, [t+32])
    return Trace(engine, tuple(tapes), tuple(writes), t, t+32, rows[88][35]+rows[88][33])


def corrupt(a, b, tick, pair, backend="auto", until=550):
    """Replace a fresh 01 in a separate copy and verify neutral entry."""
    if (a, b, tick) not in SETTLE or pair not in REPLACEMENTS:
        raise ValueError("expected a delivered pair and a different two-bit value")
    changes = [(tick, i) for i in REPLACEMENTS[pair]]
    entry = tick+11*SETTLE[a, b, tick][("11", "00", "10").index(pair)]
    if until < entry:
        raise ValueError(f"run through at least tick {entry}")
    _, rows = observe(a, b, until, backend, changes)
    _, ordinary = observe(a, b, tick, backend)
    assert rows[:tick] == ordinary[:tick]
    before, after = view(ordinary[tick]), view(rows[tick])
    assert before.tape.endswith("01")
    assert after.tape == before.tape[:-2]+pair
    assert (before.head, before.enable, before.delay) == (after.head, after.enable, after.delay)
    assert int(rows[entry][:35][::-1], 2) in neutral()
    assert reports(rows) == (None, [])
    return after.tape, entry


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--edits", action="store_true", help="also check twelve separate corruptions")
    args = ap.parse_args()
    for a, b in product(range(2), repeat=2):
        r = replay(a, b, args.backend)
        print(r.runner, "input", r.tapes[0], "writes", r.writes, "saved at 88", r.saved,
              "empty", r.empty, "first break", r.report)
        print(" → ".join(t or "ε" for t in r.tapes))
    if args.edits:
        for a, b, tick in SETTLE:
            for pair in REPLACEMENTS:
                tape, entry = corrupt(a, b, tick, pair, args.backend)
                print("input", f"0{a}0{b}0", "tick", tick, "tape", tape, "neutral by", entry)


if __name__ == "__main__":
    main()
