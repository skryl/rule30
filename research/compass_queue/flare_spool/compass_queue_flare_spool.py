"""An unbounded generated queue ending at two fixed physical read pins.

The physical halt detector sees only site 2. A separate calibrated
observer uses two additional fixed sites and one moving data tap.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("00", "01"))
LEFT = "".join(bit(63-i) for i in range(143))
RIGHT = "".join(bit(65+i) for i in range(143))


def seed(n, last):
    if last not in ("0", "1"):
        raise ValueError("last symbol must be a bit")
    return "10"*natural(n)+("10" if last == "0" else "01")


def install(word):
    if (not binary(word) or len(word) % 2 or
            word[:-2] != "10"*(len(word)//2-1) or word[-2:] not in ("10", "01")):
        raise ValueError("expected (10)^n followed by 10 or 01")
    return Row(word[-1], 26+286*len(word), LEFT, RIGHT)


def observe(n, p, phase, b):
    """Decode a pair index, a phase and the current tap value."""
    tag = f"{b}{1-b}"
    if p <= n:
        if not phase:
            return "10"*(n-p)+tag+"00"*p
        if p < n:
            return "0"+"10"*(n-p-1)+tag+"00"*(p+1)
        return str(1-b)+"00"*(n+b)
    return ("00"*max(0, 2*n+1-p)+"0"+str(1-b))[phase:]


@dataclass(frozen=True)
class Contact:
    tick: int
    phase: int
    site: int | None
    raw: int | None
    tape: str


@dataclass(frozen=True)
class Reading:
    runner: str
    contacts: tuple[Contact, ...]
    clock: str
    first: int | None


def windows(k):
    out = [(t, 2, 1) for t in range(51+572*(k+3))]
    for r in range(1, k+4):
        q = max(k-r, 0)
        out += [(11+572*r, i, 1) for i in (9, 21+286*q)]
        out += [(35+572*r, i, 1) for i in {10, 10+286*q}]
    return sorted(out)


def read(k, d):
    n = k//2-1
    t = 583
    cells = []
    for j in range(2*(k+3)):
        phase = d[t, 2]
        if not phase and not d[t-1, 2]:
            cells.append(Contact(t, 0, None, None, ""))
            break
        p = j//2
        q = max(0, k-p-1)
        site = (10 if phase else 21)+286*q
        raw = d[t, site]
        guard = d[t-24*phase, 9]
        b = (raw ^ phase) & (1-guard)
        w = observe(n, p, phase, b)
        cells.append(Contact(t, phase, site, raw, w))
        if phase:
            t += 548 if guard or d[t, 10] else 15
        else:
            t += 24
    return tuple(cells)


def replay(n, last, *, backend="auto"):
    w = seed(n, last)
    k = len(w)
    queries = windows(k)
    runner, bits = sample(install(w), queries, backend)
    d = {(t, i): int(b) for (t, i, _), b in zip(queries, bits)}
    clock = "".join(str(d[t, 2]) for t in range(51+572*(k+3)))
    first = first_end(clock, "00")
    events = read(k, d)
    # The reference program is used only after both observations.
    assert [(e.phase, e.tape) for e in events] == list(PROGRAM.states(w, 2*(k+3)-1))
    assert first == (None if last == "1" else 50+572*k)
    ref = (BEAT*(len(clock)//11+1))[:len(clock)]
    assert clock[:first] == ref[:first]
    assert events[2*k-2].site == 21 and events[2*k-1].site == 10
    assert events[2*k-1].raw == int(last)
    if first is not None:
        assert first == events[-1].tick and ref[first] == "1"
    return Reading(runner, events, clock, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("last", choices=("0", "1"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    r = replay(args.n, args.last, backend=args.backend)
    print(r.runner, seed(args.n, args.last))
    print("command tick phase site raw tape")
    for i, e in enumerate(r.contacts):
        print(i, e.tick, e.phase, e.site, e.raw, e.tape or "ε")
    print("first 00 at site 2", r.first)
