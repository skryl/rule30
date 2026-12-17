"""One distant input bit, an arbitrarily delayed write and a fixed reread pin.

Modes 'sent' and 'live' are unmodified Rule 30 orbits. The other modes
are controlled diagnostics on separate copies of those orbits.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_drift_scan.compass_queue_flare_drift_scan import Contact, FILL, LEFT, PROGRAM, pin, tape, view
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

MODES = ("sent", "live", "insert", "remove", "restore")


def install(m, n, sent):
    k = 7*natural(m)+6+2*natural(n)
    return Row("0" if sent else "1", 26+286*k, LEFT, FILL[1:144])


def spot(m, n, age):
    if natural(age) > 2*natural(m):
        raise ValueError("age exceeds the trip to the head")
    return 35+572*(2*natural(n)+age), 10+286*(7*m+6-age)


@dataclass(frozen=True)
class Reading:
    runner: str
    changes: tuple[tuple[int, int], ...]
    contacts: tuple[Contact, ...]
    raw: str
    clock: str
    first: int | None


def controls(m, n, mode, age):
    a = spot(m, n, age)
    if mode == "restore":
        if not age:
            raise ValueError("restore after at least one command")
        return spot(m, n, 0), a
    if mode in ("insert", "remove"):
        return (a,)
    if mode in ("sent", "live"):
        return ()
    raise ValueError("unknown mode")


def replay(m, n, mode="sent", *, age=None, backend="auto"):
    if age is None:
        age = 2*m
    changes = controls(m, n, mode, age)
    sent = mode in ("sent", "remove")
    row = install(m, n, sent)
    cap = 7*m+6
    end = 50+572*(cap+2*n)
    sites = {0}
    for q in range(cap+1):
        sites.update((pin(q), 7+286*q, 11+286*q))
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(s+572*j, x, 1) for j in range(cap+2*n+1)
                for s in (49, 50) for x in sites]
    trip = [spot(m, n, i) for i in range(2*m+1)]
    windows += [(t, x, 1) for t, x in trip]
    if n and mode in ("sent", "live"):
        for t, x in (trip[0], trip[-1]):
            windows += [(u, x, 1) for u in range(t)]
    windows.sort()
    runner, bits = sample(row, windows, backend, flips=changes)
    d = {(t, s): b for (t, s, _), b in zip(windows, bits)}
    clock = "".join(d[t, 2] for t in range(end+1))
    alarm = first_end(clock, "00")
    ref = (BEAT*(end//11+1))[:end+1]
    assert clock[:alarm] == ref[:alarm]

    # The line is sampled immediately before any change to it.
    raw = "".join(d[a] for a in trip)
    if n and mode in ("sent", "live"):
        for t, x in (trip[0], trip[-1]):
            assert all(d[u, x] == bit(38+x+39*u) for u in range(t))
    if mode == "insert":
        assert raw == "1"*(age+1)+"0"*(2*m-age)
    elif mode == "restore":
        assert raw == "1"+"0"*age+"1"*(2*m-age)
    elif mode == "remove":
        assert raw == "0"*(age+1)+"1"*(2*m-age)
    else:
        assert raw == ("0" if sent else "1")*(2*m+1)

    cells = []
    t = 50-m % 2
    for _ in range(cap+2*n+1):
        q, phase, word = view(m, {s: int(d[t, s]) for s in sites})
        cells.append(Contact(t, q, phase, word))
        if not word:
            break
        t += 571 if clock[t] == "1" else 573

    # Compare only after physical sampling and decoding.
    ordinary = list(PROGRAM.states(tape(m), cap+2*n))
    altered = list(PROGRAM.states(tape(m, m), cap))
    start = 2*n+(age if mode == "insert" else 0)
    stop = (2*n+age if mode in ("restore", "remove") else cap+2*n+1)
    if mode == "live":
        stop = start
    expected = ordinary[:start]+altered[start-2*n:stop-2*n]+ordinary[stop:]
    assert [(e.phase, e.tape) for e in cells] == expected
    for i, pos in enumerate(trip):
        symbol = str(1-int(d[pos])) if pos not in changes else d[pos]
        assert cells[2*n+i].tape[2*m-i] == symbol
    assert alarm == (end if mode in ("sent", "insert") else None)
    if alarm is not None:
        assert not cells[-1].tape and cells[-1].tick == alarm and ref[alarm] == "1"
    return Reading(runner, changes, tuple(cells), raw, clock, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--mode", choices=MODES, default="sent")
    parser.add_argument("--age", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    out = replay(args.m, args.n, args.mode, age=args.age, backend=args.backend)
    print(out.runner, "external changes", out.changes or "none")
    print("write and read pins", spot(args.m, args.n, 0), spot(args.m, args.n, 2*args.m))
    print("raw pins before any edit", out.raw)
    print("command tick station phase tape")
    for j, e in enumerate(out.contacts):
        print(j, e.tick, e.station, e.phase, e.tape or "ε")
    print("first 00 at site 2", out.first)
