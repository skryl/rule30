"""Literal majority at a scheduled Meter append. The alarm reads only x=-26."""
import argparse
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM, Trace, tape

WALL = "".join(str(col >> 12 & 1) for col in COLUMNS)
FRAME = 0x112015B3
DATA = (26, 27, 28)
WORDS = tuple(map("".join, product("01", repeat=3)))


def install(bits, tail="0"):
    if bits not in WORDS:
        raise ValueError("expected three bits in increasing site order")
    word = FRAME | (int(bits[::-1], 2) << 25)
    return Row(f"{word:063b}"[::-1], 1, WALL, tail)


def edge(t, release):
    """Protect sites through this inclusive boundary on row t."""
    if t <= 52:
        return 63-t
    if not release:
        return 11
    return 6 if t <= 71 else -2


def replay(bits, *, tail="0", edits=(), veto=False, backend="auto"):
    """Check the receiver and the first vertical 00 in one exact run.

    Optional changes are diagnostics. The ordinary orbit needs no interventions.
    """
    row = install(bits, tail)
    release = bits.count("1") >= 2
    edits = list(edits)
    end = 125 if release and not veto else 312
    if any(t < 0 or t >= end or j <= edge(t, release) for t, j in edits):
        raise ValueError("an edit is inside the protected region or outside the run")
    if veto:
        if not release or edits:
            raise ValueError("veto compares an unedited send with one restored operand")
        edits.append((52, 5))
    engine, views = sample(row, ((t, -26, 38) for t in range(end+1)), backend, flips=edits)
    clock = "".join(v[0] for v in views)
    alarm = clock.index("00")+1 if "00" in clock else None
    deviation = next((i for i, v in enumerate(clock) if v != RHYTHM[i % 13]), None)
    assert deviation == alarm == (125 if release and not veto else None)
    arrival = int(views[52][27:][::-1], 2)
    assert arrival in ((0x523,) if release else (0x153, 0x3D3))
    if veto:
        # sample() observes before diagnostic changes.
        v = views[52]
        views[52] = v[:31]+"1"+v[32:]

    events = []
    expected, empty = "1", None
    t = 0
    while t <= end:
        view = views[t]
        word = tape(view)
        assert word == expected
        appended = "1"+view[31] if word == "1" else ""
        events.append((t, word, appended))
        if not word:
            empty = t
            break
        expected = word[1:]+appended
        t += 7 if view[14] == "1" else 19
    assert empty == (97 if release and not veto else None)
    return Trace(engine, tuple(events), empty, alarm)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", choices=WORDS)
    parser.add_argument("--tail", default="0")
    parser.add_argument("--veto", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.veto and (args.bits is None or args.bits.count("1") < 2):
        parser.error("--veto requires one send word, e.g. 101")
    for w in (args.bits,) if args.bits else WORDS:
        result = replay(w, tail=args.tail, veto=args.veto, backend=args.backend)
        print(w, result.runner, "write at 52", result.commands[4][2],
              "empty", result.empty, "first 00", result.alarm)
