"""A stationary 100-tick test for permanent capture of the site 3 oscillator."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY, cover, pack, tick
from research.quick_stop.free.quick_stop_free import ARMED, install, verify
from research.quick_stop.free_fresh.quick_stop_free_fresh import even, pull

ESCAPE = 0xFA49D7A5A8E
SETTLE = ESCAPE | (1 << 60)
INITIAL = 0x77852BEC612AA5A8E


def matches(rows):
    """Check every start time. Return the final tick of each matched block."""
    word = "".join(r[3] for r in rows)
    for t in range(len(rows)-99):
        if word[t:t+66] == EARLY*6 and all(rows[t+i][24:28] == "1010"
                                          for i in (33, 55, 77, 99)):
            yield t+99


def slot(t):
    return t if t < 11 else 11 + (t-11) % 22


def menus():
    ahead = [set(range(128))]
    for t in range(33):
        if slot(t+1) == 11:
            ahead.append({42})
        else:
            ahead.append({tick(z | h << 7, 0x66F >> (t % 11) & 1) & 127
                          for z in ahead[-1] for h in (0, 1)})
    allowed = [None]*33
    target = ahead[33]
    for t in reversed(range(33)):
        c = 0x66F >> (t % 11) & 1
        target = {z for z in ahead[t] if any(
            tick(z | h << 7, c) & 127 in target for h in (0, 1))}
        allowed[t] = sorted(target)
    return ahead[:-1], allowed


def validate():
    """Rebuild the small menus, the terminal table and the inverse masks."""
    root = REPO_ROOT / "Rule30"
    table = (root / "QuickStopFreePerchTable.lean").read_text()
    ahead, allowed = menus()
    for t, (all_words, words) in enumerate(zip(ahead, allowed)):
        bits = sum(1 << z for z in all_words)
        assert f"| {t} => {hex(bits)}" in table
        indexes = {z: i+1 for i, z in enumerate(words)}
        data = pack(7, words)
        slots = pack(7, (indexes.get(i, 0) for i in range(128)))
        assert f"| {t} => ⟨{len(words)},{hex(data)},{hex(slots)}⟩" in table
    neutral = sorted(cover(False)[0][1])
    ranks = {z >> 27: i for i, z in enumerate(neutral)
             if z % (1 << 27) == ARMED + (42 << 20)}
    outside = sum(1 << i for i in range(256) if i not in ranks)
    lookup = pack(5, (ranks.get(i, 0) for i in range(256)))
    assert f"outside : Nat := {hex(outside)}" in table
    assert f"(({hex(lookup)}:Nat)" in table
    mask = outside
    for j in range(7):
        mask |= mask << (256 << j)
    states = {42: mask}
    counts = [mask.bit_count()]
    for t in reversed(range(77)):
        prev = {}
        c = 0x66F >> (t % 11) & 1
        for z in allowed[slot(t)]:
            p = pull(states.get(tick(z, c) & 127, 0), 15, z >> 6)
            q = pull(states.get(tick(z | 128, c) & 127, 0), 15, z >> 6)
            prev[z] = (p & even(15, 0)) | (q & (even(15, 0) << 1))
        states = prev
        if t % 11 == 0:
            counts.append(sum(x.bit_count() for x in states.values()))
    assert counts[-1] == 0
    return tuple(counts)


@dataclass(frozen=True)
class Perch:
    readings: tuple[str, ...]
    first_mark: int | None
    break_at: int | None


def replay(z, cycles=24, backend="auto"):
    """Sample the full orbit independently of the mask calculation."""
    if cycles < 10:
        raise ValueError("need 100 ticks to see a complete block")
    engine, rows = sample(install(z), [(t, 0, 36) for t in range(11*cycles)], backend)
    result = verify(engine, rows)
    dates = tuple(matches(rows))
    if dates:
        assert result.stop is None
        assert dates == tuple(range(dates[0], len(rows), 22))
        assert all(int(rows[t][1:36][::-1], 2) in cover(False)[0][1] for t in dates)
    return Perch(tuple(rows[t][24:28] for t in (33, 55, 77, 99)),
                 dates[0] if dates else None, result.stop)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--validate", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--cycles", type=int, default=24)
    parser.add_argument("--seed", type=lambda s: int(s, 0))
    args = parser.parse_args()
    if args.validate:
        print("Surviving states", validate())
    for z in ((ESCAPE, SETTLE, INITIAL) if args.seed is None else (args.seed,)):
        print(hex(z), replay(z, args.cycles, args.backend))


if __name__ == "__main__":
    main()
