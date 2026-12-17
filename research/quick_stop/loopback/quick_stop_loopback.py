"""Replay the stationary two-symbol (ε, 11) cyclic tag queue."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import PRELUDE, TAIL, EARLY
from research.general.rule30.rule30 import Row

WORDS = ("", "0", "1", "00", "01", "10", "11")


def encode(w):
    if w not in WORDS:
        raise ValueError("use at most two bits")
    if not w:
        z = 0x30AC85A8E
    elif len(w) == 1:
        z = 0x5A5A8E ^ (int(w) << 21)
    else:
        z = 0x1E00A5A8E ^ (0x62A00000 * int(w[0])) ^ (0x8400000 * (1-int(w[1])))
    return Row(PRELUDE[::-1]+f"{z:035b}"[::-1], -4, TAIL)


def tape(row):
    """Rows are raw sites -2 through 27, lowest site first."""
    if row[20] == "0":
        return ""
    return row[24] + ("" if row[23] == "1" else str(1-int(row[25])))


@dataclass(frozen=True)
class Replay:
    backend: str
    states: tuple[str, ...]
    writes: tuple[int, ...]
    empty: int | None
    signal: int | None


def replay(w, turns=5, backend="auto", *, diagnostic=None):
    """Check a fresh physical cone, optionally varying one cell once."""
    if turns < 1:
        raise ValueError("choose at least one turn")
    flip = None
    if diagnostic is not None:
        visit, site = diagnostic
        if w not in ("01", "11") or site not in (22, 23, 24) or visit < 0:
            raise ValueError("choose a repeating input, visit and site 22, 23 or 24")
        flip = (22*visit+(22 if site == 23 else 11), site)
        turns = max(turns, visit+2)
    end = 22*turns+65
    engine, rows = sample(encode(w), [(t, -2, 30) for t in range(end+1)], backend, flip=flip)
    if flip:
        t, site = flip
        j = site+2
        rows[t] = rows[t][:j]+str(1-int(rows[t][j]))+rows[t][j+1:]
    q, empty, states, writes = w, None, [], []
    for t, raw in enumerate(rows):
        assert (raw[:3] == "001") == (t % 11 == 0)
        if t % 11:
            continue
        rule = t % 22 == 11
        if flip and t == flip[0]:
            if site == 23:
                assert q == "11"
                q = "10"
            elif site == 22:
                assert q == "1"
                q = "0"
            else:
                assert q == "1"
                rule = False
        assert tape(raw) == q, (w, t, raw, q)
        states.append(q)
        if not q:
            empty = t
            break
        write = rule and q[0] == "1"
        assert (raw[23:25]+raw[26] == "111") == write
        if write:
            writes.append(t)
        q = q[1:]+("11" if write else "")
    clock = "".join(r[5] for r in rows)
    hits = [t for t in range(4, len(rows)) if clock[t-4:t+1] == "11101"]
    spot = [t for t, raw in enumerate(rows) if raw[2:7] == "11011"]
    stop = next((t for t, bit in enumerate(clock) if bit != EARLY[t % 11]), None)
    assert stop == (None if empty is None else empty+21)
    assert hits == spot == ([] if stop is None else [stop])
    return Replay(engine, tuple(states), tuple(writes), empty, stop)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--turns", type=int, default=5)
    cli.add_argument("--edits", action="store_true")
    args = cli.parse_args()
    for word in WORDS:
        r = replay(word, args.turns)
        print(word or "ε", r.backend, *[q or "ε" for q in r.states[:9]],
              "first empty", r.empty, "first loss", r.signal)
        if args.edits and word in ("01", "11"):
            for pin in (22, 23, 24):
                r = replay(word, args.turns, diagnostic=(args.turns-1, pin))
                print("  edit", pin, "first empty", r.empty, "first loss", r.signal)
