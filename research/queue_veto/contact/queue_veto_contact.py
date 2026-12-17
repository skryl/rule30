"""Read five samples from one stationary Canal column on every tick."""
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, SAFE

CYCLE = f"{CLOCK:013b}"[::-1]
NORMAL = frozenset((CYCLE*2)[i:i+5] for i in range(13))
ACTIVE = 0x27316
QUIET = 0x27336


def locks():
    """Expand the verified eleven-cell trap by its 13 phases."""
    states = [SAFE]
    for level in CYCLE:
        states.append(frozenset(((2*z+int(level)) ^ (z | z >> 1)) % 2048
                                for s in states[-1] for z in (s, s+2048)))
    if not states.pop() <= SAFE:
        raise AssertionError("open lock")
    return states


LOCKS = locks()


@dataclass(frozen=True)
class Reading:
    first: int | None
    alarm: int | None
    pair: int | None
    triple: int | None
    lock: int | None
    column: str


def replay(seed, phase=11, through=100, tail="0", edit=None, backend="auto"):
    wall = "".join(str(v >> phase & 1) for v in COLUMNS)
    x = Row(f"{seed:026b}"[::-1], 1, wall, tail)
    windows = [(t, -7, 19) for t in range(through+1)]
    flip = None if edit is None else (edit, 1)
    mode, rows = sample(x, windows, backend, flip=flip)
    if edit is not None:
        # The native runner samples before applying a diagnostic edit.
        r = rows[edit]
        rows[edit] = r[:8]+str(1-int(r[8]))+r[9:]
    tip = "".join(r[7] for r in rows)
    west = "".join(r[0] for r in rows)
    first = next((t for t, r in enumerate(rows) if r[7:9] == "01"), None)
    locked = next((t for t, r in enumerate(rows)
                   if (first is None or t < first)
                   and int(r[8:][::-1], 2) in LOCKS[(phase+t) % 13]), None)
    alarm = next((t for t in range(4, through+1) if tip[t-4:t+1] not in NORMAL), None)
    pair = west.find("00")+1 if "00" in west else None
    triple = tip.find("000")+2 if "000" in tip else None
    return mode, Reading(first, alarm, pair, triple, locked, tip)


if __name__ == "__main__":
    for z, edit in ((ACTIVE, None), (QUIET, None), (ACTIVE, 39)):
        engine, r = replay(z, edit=edit)
        print(engine, hex(z), edit, r)
