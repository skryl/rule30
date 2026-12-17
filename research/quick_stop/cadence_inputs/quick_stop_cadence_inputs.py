"""Independent literal write selectors for all sixteen four-bit inputs.

Sites 35 and 43 are the only data-dependent cells for b and d. The four
supports depend on the discarded inputs a and c. Additional diagnostic
runs change the first selected write at tick 30.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.cadence.quick_stop_cadence import Event, Pins, Trace, decode, reports
from research.quick_stop.free.quick_stop_free import install

SUPPORT = {
    "00": 0xB08A5B6DEA5A8E,
    "01": 0x488318CE0A5A8E,
    "10": 0x19F08100FA5A8E,
    "11": 0x66FAE3E26A5A8E,
}
TRIALS = ("0000", "1001", "1111")


def seed(word):
    if len(word) != 4 or set(word) - {"0", "1"}:
        raise ValueError("expected four bits")
    a, b, c, d = word
    base = SUPPORT[a+c]
    return base | (int(b) << 34) | (int(d) << 42)


def observe(word, end, backend="auto", edit=False):
    flips = [(30, 30)] if edit else []
    engine, rows = sample(install(seed(word)), [(t, 3, 29) for t in range(end+1)],
                          backend, flips=flips)
    if edit:
        # The raw runner samples immediately before an intervention.
        r = rows[30]
        rows[30] = r[:27]+str(1-int(r[27]))+r[28:]
    return engine, [Pins(int(r[0]), int(r[24]), int(r[27]), int(r[28])) for r in rows]


def replay(word, backend="auto", turns=16, edit=False):
    """Check the contacts and site-3 signal on a raw autonomous or edited copy."""
    if turns < 10:
        raise ValueError("allow at least ten contacts")
    if edit and word not in TRIALS:
        raise ValueError("choose a certified diagnostic input")
    engine, pins = observe(word, 22*turns+280, backend, edit)
    target = word
    if edit:
        target = word[0]+str(1-int(word[1]))+word[2:]
    # Inspect an edited run from the changed contact onward. The previous
    # contact in a lookahead decoder could already see the later change.
    t, tape, j = (30, target[1:], 1) if edit else (3, word, 0)
    empty, events = None, []
    while j < turns:
        p = pins[t]
        seen = decode(pins, t)
        assert seen == tape and j % 2 == p.clock
        events.append(Event(t, seen, 30 if p.clock else 31, p.head, bool(seen and p.append)))
        if not tape:
            empty = 22*j
            break
        assert p.head == int(tape[0])
        assert p.append == (j % 2 and tape[0] == "1")
        if j >= 9:
            assert p.extra == (target[1] == target[3] == "1")
        tape = tape[1:]+("01" if j % 2 and tape[0] == "1" else "")
        t += p.step
        j += 1
    stopped = target[1] == target[3] == "0"
    assert empty == (88 if stopped else None)
    report = 120 if stopped else None
    assert reports(pins) == ([120] if stopped else [])
    first = next((j for j, p in enumerate(pins) if str(p.clock) != EARLY[j % 11]), None)
    assert first == report
    return Trace(engine, tuple(events), empty, report)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--edits", action="store_true")
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    words = ["".join(bits) for bits in product("01", repeat=4)]
    for edited in ([False, True] if args.edits else [False]):
        for w in TRIALS if edited else words:
            r = replay(w, args.backend, edit=edited)
            status = "edit at 30" if edited else "ordinary"
            print(r.runner, w, status, "→", " → ".join(e.tape or "ε" for e in r.events[:7]),
                  "site 3 alarm", r.report)


if __name__ == "__main__":
    main()
