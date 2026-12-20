"""Check the generated control pair on the steering word.

The stationary detector uses only the column at zero. The remaining
samples and all restorations are diagnostics on separate copies.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import base, bits
from research.quick_library.steer_word.quick_library_steer_word import advance, seed, trigger

BASE = 0xe4580833acf70a33694752fa806fbf01027060034e7a10f48fa30f5992564aa28775af03cb59575b
PIN = 197


def first(column):
    """Completion tick of the first 10?????????0 at one fixed site."""
    return next((i+11 for i in range(len(column)-11)
                 if column[i:i+2] == "10" and column[i+11] == "0"), None)


@dataclass(frozen=True)
class Write:
    tick: int
    site: int
    bit: int
    changed: int


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    arm: int
    early: int
    late: int
    high_before: int

    @property
    def veto(self):
        return self.late if self.arm else self.early


@dataclass(frozen=True)
class Result:
    backend: str
    passes: int
    decision: int
    word: str
    alarm: int | None
    writes: tuple[Write, ...]
    contacts: tuple[Contact, ...]


def replay(x, limit=100, *, backend="auto", compare=True):
    """Check a turn or the first entry into the absorbing eastbound state."""
    initial = seed(x)
    states = [x]
    while not trigger(x) and x % 4 != 2:
        if len(states) > limit:
            raise ValueError("no turn or lock within the replay limit")
        x = advance(x)
        states.append(x)
    n = len(states)-1
    turn = trigger(x)
    decision = 11*(n+1)
    end = 11*n+153+65*((19+n-11-3)//19)+48
    windows = [(t, 0, 1) for t in range(end+1)]
    for i, w in enumerate(states):
        windows.append((11*i, 49+i, max(7, w.bit_length()+1)))
        windows.append((11*(i+1), 46+i, 1))
        if i:
            windows.extend((11*i-r, 49+i, 4) for r in range(1, 8))
    windows.sort()
    name, samples = orbits.sample(initial, windows, backend)
    raw = dict(zip(windows, samples))
    column = "".join(raw[t, 0, 1] for t in range(end+1))
    expected = "".join(str(base(-19-25*t)) for t in range(end+1))
    event = first(column)
    assert (event is not None) == turn
    assert column[:decision] == expected[:decision]
    if not turn:
        assert column == expected
    path, contacts = [], []
    for i, w in enumerate(states):
        t, site = 11*i, 49+i
        width = max(7, w.bit_length()+1)
        assert raw[t, site, width] == bits(w, width)
        assert int(raw[t+11, 46+i, 1]) == trigger(w)
        if not i:
            continue
        a, b, c = map(int, raw[t-2, site, 4][1:])
        left = int(not (a or b))
        right = left | (a ^ (b | c))
        assert w % 4 == left+2*right
        assert raw[t-1, site, 4][:2] == f"0{left}"
        early, late = b, int(raw[t-1, site, 4][2])
        slot = t-2+a
        high_before = next(d for d in (1, 3, 5) if raw[slot-d, site, 4][2] == "1")
        con = Contact(slot, site+2, a, early, late, high_before)
        contacts.append(con)
        assert con.veto == (w % 4 == 2)
        if w % 4 == 2:
            assert i == n and not turn
            continue
        assert left == right
        offset = 1-left
        assert int(raw[t-1-offset, site, 4][offset]) == 1-left
        path.append(Write(t, site+offset, left, t-offset))
    if turn and n:
        assert states[-1] % 32 == 19 and states[-2] % 16 == 12
    if turn and n >= 2:
        assert path[-2:] == [Write(11*n-11, 49+n, 0, 11*n-12),
                             Write(11*n, 49+n, 1, 11*n)]
    if compare and turn:
        for wi, sender in [*enumerate(path), *enumerate(contacts)]:
            # orbit_fast takes its samples before applying a requested edit.
            probes = [(t, 0, 1) for t in range(end+1)]
            targets = (path[wi:] if isinstance(sender, Contact) else path[wi+1:])
            probes.extend((r.tick, r.site, 1) for r in targets)
            late = [(11*r+s, 52+r, 1) for r in range(wi+1, (end-10)//11+1)
                    for s in (9, 10)]
            probes.extend(late)
            probes.append((decision, 46+n, 1))
            probes.sort()
            changed = dict(zip(probes, orbits.sample(initial, probes, backend,
                               flip=(sender.tick, sender.site))[1]))
            assert "".join(changed[t, 0, 1] for t in range(end+1)) == expected
            assert changed[decision, 46+n, 1] == "0"
            assert all(changed[key] == "1" for key in late)
            assert all(int(changed[s.tick, s.site, 1]) != s.bit for s in targets)
    return Result(name, n, decision, bits(x, 7), event, tuple(path), tuple(contacts))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--path", action="store_true")
    args = parser.parse_args()
    for value in (0, 1):
        r = replay(BASE | (value << PIN), backend=args.backend)
        print(r.backend, "site 246", value, "after", r.passes, "rewrites",
              "turn" if r.alarm else "locked", "first report", r.alarm)
        if args.path:
            for i, pick in enumerate(r.contacts):
                print(pick, r.writes[i] if i < len(r.writes) else "locked")
