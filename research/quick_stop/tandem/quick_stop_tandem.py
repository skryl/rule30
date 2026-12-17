"""Two stationary writes, joint retention and a physical empty-queue alarm.

The main run has no edits. Control experiments use separate copies. All
tape views and gate values are computed from the raw cells in one row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY, cover
from research.quick_stop.free.quick_stop_free import choose, install

SEED = 0x2C829A837AA5A8E
INPUT = "01010"
SETTLE = {(44, 24): 23, (44, 43): 22, (88, 24): 2, (88, 43): 5}


@dataclass(frozen=True)
class View:
    tape: str
    head: int
    enable: int
    delay: int

    @property
    def write(self):
        return self.head and self.enable


def view(raw):
    """Sites 1 through 45 in increasing order, without a command counter."""
    if len(raw) != 45 or set(raw) - {"0", "1"}:
        raise ValueError("expected sites 1 through 45")
    x = [0] + list(map(int, raw))
    if not x[40] and x[28] == x[30]:
        length = 3
    elif x[33] or (not x[27] and not x[32]):
        length = 1 if x[31] else (0 if x[21] else 4)
    else:
        length = 2 if x[21] or x[34] else 5
    head = x[29] ^ x[35] ^ x[45] ^ 1
    gate = x[23] ^ x[26] ^ x[29] ^ 1
    slots = [head, x[37] ^ (x[34] | x[44]), x[21] | (x[30] == x[33]), x[24], x[43]]
    return View("".join(map(str, slots[:length])), head, gate, choose(int(raw[20:27][::-1], 2)))


@dataclass(frozen=True)
class Trace:
    runner: str
    tapes: tuple[str, ...]
    writes: tuple[int, ...]
    empty: int
    report: int
    saved: str


def observe(changes, end, backend):
    engine, rows = sample(install(SEED), [(t, 1, 45) for t in range(end+1)],
                          backend, flips=changes)
    for t, i in changes:
        # The runner returns its sample immediately before a requested flip.
        raw = rows[t]
        rows[t] = raw[:i-1]+str(1-int(raw[i-1]))+raw[i:]
    return engine, rows


def reports(rows):
    clock = "".join(r[2] for r in rows)
    first = next((t for t, b in enumerate(clock) if b != EARLY[t % 11]), None)
    words = [t for t in range(4, len(clock)) if clock[t-4:t+1] == "11101"]
    return first, words


def replay(first=True, second=True, backend="auto"):
    """Set first or second false to invert only the corresponding enable pin."""
    changes = [(22, 26)] if not first else []
    if not second:
        changes.append((66, 23))
    engine, rows = observe(changes, 320, backend)
    tape, tapes, writes = INPUT, [], []
    for j in range(10):
        t = 22*j
        current = view(rows[t])
        tapes.append(current.tape)
        assert current.tape == tape, (t, current.tape, tape)
        if not tape:
            assert current.delay == 2
            break
        assert current.delay == 0 and current.head == int(tape[0])
        enabled = first if j == 1 else second if j == 3 else True
        write = j % 2 and tape[0] == "1" and enabled
        assert current.write == write
        if write:
            writes.append(t)
        tape = tape[1:]+("01" if write else "")
    else:
        raise AssertionError("no empty queue")
    assert t == 22*(5+2*first+2*second)
    assert all(choose(int(rows[k][20:27][::-1], 2)) == 0 for k in range(0, t, 11))
    assert rows[44][42] == rows[66][23] == rows[88][28] == str(int(first))
    assert rows[88][42] == str(int(second))
    assert reports(rows) == (t+32, [t+32])
    return Trace(engine, tuple(tapes), tuple(writes), t, t+32, rows[88][28]+rows[88][42])


@lru_cache(None)
def neutral():
    return cover(False)[0][1]


def corrupt(tick, site, backend="auto", until=800):
    """Change one newly delivered bit in an otherwise unmodified run."""
    if (tick, site) not in SETTLE:
        raise ValueError("choose tick 44 or 88 and site 24 or 43")
    entry = tick+11*SETTLE[tick, site]
    if until < entry:
        raise ValueError(f"run through at least tick {entry}")
    _, rows = observe([(tick, site)], until, backend)
    after = view(rows[tick])
    before = view(observe([], tick, backend)[1][-1])
    assert before.tape[3:] == "01"
    assert after.tape == before.tape[:3]+("11" if site == 24 else "00")
    assert (before.head, before.enable) == (after.head, after.enable)
    assert int(rows[entry][:35][::-1], 2) in neutral()
    assert reports(rows) == (None, [])
    return after.tape, entry


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--edits", action="store_true", help="include the seven diagnostic runs")
    args = ap.parse_args()
    trials = [(True, True)]
    if args.edits:
        trials += [(True, False), (False, True), (False, False)]
    for a, b in trials:
        r = replay(a, b, args.backend)
        print(r.runner, "writes", r.writes, "saved at 88", r.saved,
              "empty", r.empty, "first break", r.report)
        print(" → ".join(t or "ε" for t in r.tapes))
    if args.edits:
        for tick, site in SETTLE:
            tape, entry = corrupt(tick, site, args.backend)
            print("edit", tick, site, "tape", tape, "neutral by", entry)


if __name__ == "__main__":
    main()
