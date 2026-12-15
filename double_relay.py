"""Two consecutive Rule 30 joint-zero tests controlling signed debits."""
import argparse
from typing import NamedTuple

from double_counter import (CLOCK, TICKS, State, _dates, _guard, _write, delay,
                            inverse, read_flags, sweep)
from orbits import cone, sample
from rule30 import Row


HEAD = 0x804E37C831FD28277AAAAAAB0A7
PROGRAM = 0x4C3E6A65EDF35DF0829E0E8A532700AE
LARGE = 0x4C3E6A65EDF35DF09E093293D9CBC913


def _bit(x):
    if not isinstance(x, int) or x not in (0, 1):
        raise ValueError("expected a bit")
    return int(x)


def command(q):
    """Read the pre-state. Phase zero holds B, and B zero enables the gate."""
    if q.mask:
        raise ValueError("relay states use an unmasked port")
    debit = (q.c != 0) if q.b == 0 else q.b % 2
    return State((q.a-1) % 16, q.b-(q.a != 0), q.c-debit, 0)


def state(bit, date):
    """The two signed histories, with date zero the first B-zero command."""
    a = _bit(bit)
    if date <= 0:
        return State(0, 0, 2*a, 0).at(date)
    if date == 1:
        return State(15, 0, a, 0)
    return State(14, -1, 0, 0).at(date-2)


def _extra(m):
    if not isinstance(m, int) or m < 0:
        raise ValueError("expected a nonnegative integer")
    return 2*max(0, m-1)


def family_state(m, date):
    """The same instruction with C=2m at the first B-zero command."""
    q = state(int(m != 0), date)
    return State(q.a, q.b, q.c+_extra(m), 0)


def family_install(m, date=0, backend="auto"):
    """A complete row at any signed command date, with both tails fixed."""
    events = family_state(m, 2).events()
    wait = max(events)
    head = HEAD + ((m != 0) << 10)
    word = sweep((head << 128) | (LARGE if m >= 2 else PROGRAM), 128)
    for i in range(1, wait+1):
        tag = events.get(i, 0)
        word = _guard(_write(word, "0"*51), tag) if tag else _write(word, "0"*TICKS)
    anchor = Row(f"{word:b}"[::-1], left=CLOCK.left)
    z = date - 2 - wait
    if not z:
        return anchor
    if z > 0:
        start = -93*z
        length = len(anchor.data)+TICKS*z-start
        _, (data,) = sample(anchor, [(TICKS*z, start, length)], backend)
    else:
        start = 992*z
        data = inverse(-TICKS*z, cone(anchor, start-TICKS*z, len(anchor.data)), backend)
    return Row(data, start, left=CLOCK.left)


def install(bit, date=0, backend="auto"):
    """Original two single-cell inputs."""
    return family_install(_bit(bit), date, backend)


def identify(edge, suffix):
    """Determine (history bit, date) from the rightmost address and 98 cells."""
    date, rem = divmod(edge-107, TICKS)
    if rem or len(suffix) != 98 or not suffix.endswith("1") or set(suffix) - {"0", "1"}:
        raise ValueError("expected an aligned 98-cell suffix")
    ticks = TICKS*date
    observed = sweep(int(suffix[::-1], 2), max(0, -ticks))
    for a in (0, 1):
        if observed == sweep((HEAD >> 10) + a, max(0, ticks)):
            return a, date
    raise ValueError("suffix does not belong to a relay history")


def _identify_row(row):
    if row.right.strip("0") or "1" not in row.data:
        raise ValueError("expected a finite rightmost one")
    edge = row.start + row.data.rindex("1")
    return identify(edge, cone(row, edge-97, edge+1))


def _read(row, m, date):
    q = family_state(m, date)
    if 0 <= date <= 2:
        return State(q.a, q.b, _extra(m)+amount(cone(row, 0, 33)), 0)
    return q


def decode(row):
    """Recover the state for either single-cell input, including edited rows."""
    return _read(row, *_identify_row(row))


def family_decode(row, backend="auto"):
    """Recover any ordinary family state from the row alone.

    Look for a C-zero event on or after date 2. Its date recovers the
    magnitude above the live residue. The patch length bounds the search
    because the whole interval up to the final event fits in the encoding.
    """
    bit, date = _identify_row(row)
    if not bit:
        return _read(row, 0, date)
    lo, count = 2-date, 1
    limit = max(0, lo)+len(row.data)//TICKS
    while lo <= limit:
        hi = min(limit, lo+count-1)
        for k, raw in enumerate(_dates(row, lo, hi, backend), lo):
            if read_flags(raw) & 2:
                high = -state(1, date+k).c
                if high % 2:
                    raise ValueError("invalid high amount")
                return _read(row, 1+high//2, date)
        lo, count = hi+1, 2*count
    raise ValueError("missing C-zero event")


def amount(raw):
    """Live signed C residue at the station, including forced debits."""
    if raw[10] == "0":
        return 0
    sign = -1 if raw[26] != raw[32] else 1
    return sign * (1 if raw[18] == "1" else 2)


def _station(raw, q, extra=0):
    low = q.c-extra
    if (amount(raw), int(raw[9]), int(raw[10]), int(raw[18]), raw[26] != raw[32]) != (
            low, q.b != 0, low != 0, q.c % 2, low < 0):
        raise AssertionError(("station wires", raw, q))
    if read_flags(raw) != q.tag():
        raise AssertionError(("station marker", raw, q))


class Trial(NamedTuple):
    levels: tuple
    applied: tuple
    amounts: tuple
    reports: tuple


def trial(bit, r=None, s=None, backend="auto"):
    """Compare the two single-cell inputs."""
    return family_trial(_bit(bit), r, s, backend)


def family_trial(m, r=None, s=None, backend="auto"):
    """Optionally set just site 9 after tick 1 and/or 65, before further steps.

    Samples at ticks 1 and 65 give the original gate levels. The comparison
    runs use the same complete launch. The finite cut at 64 covers the full
    second light cone. The original high amount is held fixed during
    the diagnostic comparison.
    """
    x = family_install(m, backend=backend)
    bit, extra = int(m != 0), _extra(m)
    c = 2*m
    raw = cone(x, 0, 33)
    _station(raw, family_state(m, 0), extra)
    amounts, reports = [extra+amount(raw)], [read_flags(raw)]
    levels, applied = [], []
    for k, request in enumerate((r, s)):
        # Site 8 is low in the marker. Hence this is the unedited OR.
        gate = int(raw[9:11] != "00")
        level = gate if request is None else _bit(request)
        flip = None if gate == level else (1, 9)
        lo, stop = (-320, 172) if k == 0 else (-256, 236)
        windows = [(1, 9, 1)] + [(t, 0, 11) for t in range(1, TICKS)]
        windows.append((TICKS, lo, stop-lo))
        _, samples = sample(x, windows, backend, flip=flip)
        if int(samples[0]) != gate or any(map(read_flags, samples[1:-1])):
            raise AssertionError(("unexpected gate or intermediate marker", k))
        x = Row(samples[-1], lo)
        raw = cone(x, 0, 33)
        c -= level
        expected = State(15-k, -k, c, 0)
        _station(raw, expected, extra)
        if _identify_row(x) != (bit, k+1) or _read(x, m, k+1) != expected:
            raise AssertionError(("alternate command", k))
        levels.append(gate)
        applied.append(level)
        first = applied[0]
        if k == 0:
            if (x[74], x[72]) != (1-bit, 1-(bit ^ first)):
                raise AssertionError("first gate history")
        elif (x[138], x[136], x[72]) != (1-bit, bit ^ first, level ^ (bit & first)):
            raise AssertionError("second gate history")
        amounts.append(extra+amount(raw))
        reports.append(read_flags(raw))
    if m <= 1 and (cone(x, -256, 0) != cone(CLOCK, -256, 0) or raw[:2] != "11"):
        raise AssertionError("terminal clock disagrees")
    return Trial(tuple(levels), tuple(applied), tuple(amounts), tuple(reports))


class Record(NamedTuple):
    date: int
    registers: State
    report: int
    spend_b: int
    spend_c: int


def replay(bit, start=0, commands=3, backend="auto"):
    """Original two single-cell inputs."""
    return family_replay(_bit(bit), start, commands, backend)


def family_replay(m, start=0, commands=3, backend="auto"):
    """Read every marker tick and all command taps on one unedited orbit.

    The last record also includes its debit wires, sampled within that command.
    """
    if commands < 0:
        raise ValueError("expected a nonnegative command count")
    x = family_install(m, start, backend)
    bit = int(m != 0)
    windows = []
    for k in range(commands+1):
        t, i = TICKS*k, start+k
        e = 107 + TICKS*i
        j = e-27
        d = delay((-i) % 16, 0)
        windows += [(t, 0, 33), (t, e-97, 98), (t+1, 9, 1),
                    (t+d, j+d, 1), (t+63, j+65, 2)]
        windows += [(t+u, 0, 11) for u in range(1, TICKS)]
    ordered = sorted(range(len(windows)), key=lambda k: windows[k][0])
    _, data = sample(x, (windows[k] for k in ordered), backend)
    raw = [None]*len(windows)
    for index, cells in zip(ordered, data, strict=True):
        raw[index] = cells
    cells = iter(raw)
    records = []
    q = family_state(m, start)
    for k in range(commands+1):
        i = start+k
        fixed, strip, gate, moving_q, pair = (next(cells) for _ in range(5))
        if identify(107+TICKS*i, strip) != (bit, i) or family_state(m, i) != q:
            raise AssertionError(("history", i))
        port = State(q.a, q.b, q.c if q.b else 0, 0).port()
        if int(strip[-28:][::-1], 2) != port or int(strip[-27]) != q.b % 2:
            raise AssertionError(("moving controller", i))
        report = read_flags(fixed)
        if report != q.tag() or any(read_flags(next(cells)) for _ in range(1, TICKS)):
            raise AssertionError(("marker", i))
        if i in (0, 1, 2):
            _station(fixed, q, _extra(m))
        enabled = bool(report & 1)
        if int(fixed[18] if enabled else moving_q) != q.c % 2:
            raise AssertionError(("C parity", i))
        b, c = int("1" in pair), int(gate if enabled else strip[-27])
        nxt = command(q)
        if (q.b-b, q.c-c) != (nxt.b, nxt.c):
            raise AssertionError(("debit wires", i))
        records.append(Record(i, q, report, b, c))
        q = nxt
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", type=int, default=1, help="C is 2m on date zero")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--commands", type=int, default=3)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    print(" date   A     B     C   tag   debit B  debit C")
    for date, q, tag, b, c in family_replay(args.m, args.start, args.commands, args.backend):
        print(f"{date:5} {q.a:3} {q.b:5} {q.c:5} {tag:5} {b:9} {c:8}")
    for first in (0, 1):
        for second in (0, 1):
            print(family_trial(args.m, first, second, args.backend))
