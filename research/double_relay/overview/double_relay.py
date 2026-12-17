"""Physical Rule 30 joint-zero tests and feedback on signed counters."""
import argparse
from math import isqrt
from typing import NamedTuple

from research.double.counter.double_counter import (CLOCK, TICKS, State, _dates, _guard, _write, delay,
                            inverse, read_flags, sweep)
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


HEAD = 0x804E37C831FD28277AAAAAAB0A7
PROGRAM = 0x4C3E6A65EDF35DF0829E0E8A532700AE
LARGE = 0x4C3E6A65EDF35DF09E093293D9CBC913
PAIR = 0x1B1EAFA5F5D99D5D98EF27D75F2C4344
CARRY = 0x9375F4B0C6AC674E88DCC156067FF7E2
STEER = 0x9375F4B0C6AC674E204D6CF16AE5B669
COMPLETED = f"{0x3AA7:015b}"[::-1]
RETURNED = f"{0x2CA7:014b}"[::-1]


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


def pair_state(bit, date):
    """C is one or two on date zero. The first gate always debits."""
    a = _bit(bit)
    if date <= 0:
        return State(0, 0, 1+a, 0).at(date)
    return state(a, date)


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
    return _from_terminal(word, date-2-wait, backend)


def pair_install(bit, date=0, backend="auto"):
    """The unit and two-unit rows differ only at site 18 on date zero."""
    head = HEAD + (1 << 10) + ((1-_bit(bit)) << 18)
    return _from_terminal(sweep((head << 128) | PAIR, 128), date-2, backend)


def _from_terminal(word, z, backend):
    anchor = Row(f"{word:b}"[::-1], left=CLOCK.left)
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


def identify(edge, suffix, *, pair=False):
    """Read (history bit, date) using 98 cells, or 90 for the unit pair."""
    date, rem = divmod(edge-107, TICKS)
    width = 90 if pair else 98
    if rem or len(suffix) != width or not suffix.endswith("1") or set(suffix) - {"0", "1"}:
        raise ValueError(f"expected an aligned {width}-cell suffix")
    ticks = TICKS*date
    observed = sweep(int(suffix[::-1], 2), max(0, -ticks))
    for a in (0, 1):
        ref = (HEAD >> 18) + (1-a) if pair else (HEAD >> 10) + a
        if observed == sweep(ref, max(0, ticks)):
            return a, date
    raise ValueError("suffix does not belong to a relay history")


def _identify_row(row, pair=False):
    if row.right.strip("0") or "1" not in row.data:
        raise ValueError("expected a finite rightmost one")
    edge = row.start + row.data.rindex("1")
    return identify(edge, cone(row, edge-(89 if pair else 97), edge+1), pair=pair)


def _read(row, m, date, pair=False):
    q = pair_state(m, date) if pair else family_state(m, date)
    if 0 <= date <= 2:
        high = 0 if pair else _extra(m)
        return State(q.a, q.b, high+amount(cone(row, 0, 57), pair=pair), 0)
    return q


def pair_decode(row):
    """Recover the unit/two-unit state including any edited station value."""
    return _read(row, *_identify_row(row, True), pair=True)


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


def amount(raw, *, pair=False):
    """Live signed C residue at the station, including forced debits."""
    if raw[10] == "0":
        return 0
    p, q = (11, 56) if pair else (26, 32)
    sign = -1 if raw[p] != raw[q] else 1
    return sign * (1 if raw[18] == "1" else 2)


def _station(raw, q, extra=0, *, pair=False):
    low = q.c-extra
    if (amount(raw, pair=pair), int(raw[10]), int(raw[18])) != (low, low != 0, q.c % 2):
        raise AssertionError(("station wires", raw, q))
    if not pair and (int(raw[9]), raw[26] != raw[32]) != (q.b != 0, low < 0):
        raise AssertionError(("station flags", raw, q))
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
    return _trial(m, r, s, backend, pair=False)


def pair_trial(bit, r=None, s=None, backend="auto"):
    """Optionally force either gate on a unit/two-unit launch."""
    return _trial(_bit(bit), r, s, backend, pair=True)


def _trial(m, r, s, backend, *, pair):
    setup = pair_install if pair else family_install
    registers = pair_state if pair else family_state
    x = setup(m, backend=backend)
    bit, extra = int(m != 0), (0 if pair else _extra(m))
    q = registers(m, 0)
    c = q.c
    raw = cone(x, 0, 57)
    _station(raw, q, extra, pair=pair)
    amounts, reports = [extra+amount(raw, pair=pair)], [read_flags(raw)]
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
        raw = cone(x, 0, 57)
        c -= level
        expected = State(15-k, -k, c, 0)
        _station(raw, expected, extra, pair=pair)
        if _identify_row(x, pair) != (bit, k+1) or _read(x, m, k+1, pair) != expected:
            raise AssertionError(("alternate command", k))
        levels.append(gate)
        applied.append(level)
        first = applied[0]
        if k == 0:
            if (x[82 if pair else 74], x[72]) != (1-bit, 1-(bit ^ first)):
                raise AssertionError("first gate history")
        else:
            trace = ((bit, bit ^ first, 1-level) if pair else
                     (1-bit, bit ^ first, level ^ (bit & first)))
            if (x[146 if pair else 138], x[136], x[72]) != trace:
                raise AssertionError("second gate history")
        amounts.append(extra+amount(raw, pair=pair))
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
    return _replay(m, start, commands, backend, pair=False)


def pair_replay(bit, start=0, commands=3, backend="auto"):
    """All unedited gate, marker and controller samples on a unit/two-unit run."""
    return _replay(_bit(bit), start, commands, backend, pair=True)


def _samples(x, start, commands, backend, width):
    """One continuous orbit for every command wire and marker tick."""
    windows = []
    for k in range(commands+1):
        t, i = TICKS*k, start+k
        e = 107 + TICKS*i
        j = e-27
        d = delay((-i) % 16, 0)
        windows += [(t, 0, 76), (t, e+1-width, width), (t+1, 9, 1),
                    (t+d, j+d, 1), (t+63, j+65, 2)]
        windows += [(t+u, 0, 11) for u in range(1, TICKS)]
    ordered = sorted(range(len(windows)), key=lambda k: windows[k][0])
    _, data = sample(x, (windows[k] for k in ordered), backend)
    raw = [None]*len(windows)
    for index, cells in zip(ordered, data, strict=True):
        raw[index] = cells
    cells = iter(raw)
    for k in range(commands+1):
        fixed, strip, gate, moving_q, inputs = (next(cells) for _ in range(5))
        if any(read_flags(next(cells)) for _ in range(1, TICKS)):
            raise AssertionError(("intermediate marker", start+k))
        yield start+k, fixed, strip, gate, moving_q, inputs


def _replay(m, start, commands, backend, *, pair):
    if commands < 0:
        raise ValueError("expected a nonnegative command count")
    setup = pair_install if pair else family_install
    registers = pair_state if pair else family_state
    x = setup(m, start, backend)
    bit = int(m != 0)
    width = 90 if pair else 98
    records = []
    q = registers(m, start)
    for i, fixed, strip, gate, moving_q, inputs in _samples(x, start, commands, backend, width):
        if identify(107+TICKS*i, strip, pair=pair) != (bit, i) or registers(m, i) != q:
            raise AssertionError(("history", i))
        invert = pair and i < 0 and not bit
        port = State(q.a, q.b, (q.c ^ invert) if q.b else 0, 0).port()
        if int(strip[-28:][::-1], 2) != port or int(strip[-27]) != q.b % 2:
            raise AssertionError(("moving controller", i))
        report = read_flags(fixed)
        if report != q.tag():
            raise AssertionError(("marker", i))
        if i in (0, 1, 2):
            _station(fixed, q, _extra(m), pair=pair)
        enabled = bool(report & 1)
        if (int(fixed[18]) if enabled else int(moving_q) ^ invert) != q.c % 2:
            raise AssertionError(("C parity", i))
        b, c = int("1" in inputs), int(gate if enabled else strip[-27])
        nxt = command(q)
        if (q.b-b, q.c-c) != (nxt.b, nxt.c):
            raise AssertionError(("debit wires", i))
        records.append(Record(i, q, report, b, c))
        q = nxt
    return records


class Carry(NamedTuple):
    registers: State
    memory: bool


def carry_command(config):
    """A saved joint zero adds two to B's ordinary result."""
    q, memory = config
    nxt = command(q)
    return Carry(State(nxt.a, nxt.b+2*memory, nxt.c, 0), q.b == q.c == 0)


def carry_state(bit, date):
    """Signed history with a return to B zero on the unit input."""
    a = _bit(bit)
    q = pair_state(a, date)
    if date >= 3 and not a:
        q = State(q.a, q.b+2, q.c-(date >= 4), 0)
    return Carry(q, date == 2 and not a)


def steer_command(config):
    """Move C towards zero when B is zero. Keep the saved B direction."""
    nxt, memory = carry_command(config)
    q = config.registers
    return Carry(State(nxt.a, nxt.b, nxt.c+2*(q.b == 0 and q.c < 0), 0), memory)


def steer_state(bit, date):
    """The signed unit trajectory increments C on the fourth command."""
    q, memory = carry_state(bit, date)
    return Carry(State(q.a, q.b, q.c+2*(not bit and date >= 4), 0), memory)


def _feedback_install(bit, date, backend, program):
    head = HEAD + (1 << 10) + ((1-_bit(bit)) << 18)
    word = (head << 256) | (PAIR << 128) | program
    return _from_terminal(sweep(word, 256), date-4, backend)


def carry_install(bit, date=0, backend="auto"):
    """Append the 128 carry-program cells below the unit/two-unit pair."""
    return _feedback_install(bit, date, backend, CARRY)


def steer_install(bit, date=0, backend="auto"):
    """Change the low 64 program bits to enable signed direction control."""
    return _feedback_install(bit, date, backend, STEER)


def amount_b(raw):
    """Stationary B decoder, valid at dates 0 through 4."""
    if raw[9] == "0" and (raw[8] == "0" or raw[27] == "0"):
        return 0
    if raw[17] == raw[27] == "0":
        return -2
    return -3 if raw[75] == "1" else -1


def stored(raw):
    return read_flags(raw) == 2 and raw[26] == "1"


def carry_decode(row):
    """The live stationary amounts replace the suffix decoder at the station."""
    return _feedback_decode(row, carry_state)


def steer_decode(row):
    """Same nine live taps as carry_decode, with the Steer history outside."""
    return _feedback_decode(row, steer_state)


def _feedback_decode(row, history):
    a, i = _identify_row(row, True)
    q = history(a, i).registers
    raw = cone(row, 0, 76)
    if 0 <= i <= 4:
        q = State(q.a, amount_b(raw), amount(raw, pair=True), 0)
    return Carry(q, stored(raw))


def carry_replay(bit, start=0, commands=4, backend="auto"):
    """Replay the complete carry orbit. A negative B debit means increment."""
    return _feedback_replay(bit, start, commands, backend, steer=False)


def steer_replay(bit, start=0, commands=4, backend="auto"):
    """Both debit signs are physical. Negative means increment."""
    return _feedback_replay(bit, start, commands, backend, steer=True)


def _feedback_replay(bit, start, commands, backend, *, steer):
    history = steer_state if steer else carry_state
    advance = steer_command if steer else carry_command
    build = steer_install if steer else carry_install
    if commands < 0:
        raise ValueError("expected a nonnegative command count")
    x = build(bit, start, backend)
    records = []
    current = history(bit, start)
    for i, fixed, strip, gate, moving_q, inputs in _samples(x, start, commands, backend, 90):
        q, memory = current
        if identify(107+TICKS*i, strip, pair=True) != (bit, i) or history(bit, i) != current:
            raise AssertionError(("history", i))
        upper = state(1, i)
        port = State(upper.a, upper.b, upper.c if upper.b else 0, 0).port()
        if int(strip[-28:][::-1], 2) != port or int(strip[-27]) != q.b % 2:
            raise AssertionError(("moving controller", i))
        report = read_flags(fixed)
        if report != q.tag() or stored(fixed) != memory:
            raise AssertionError(("marker or memory", i))
        if fixed.startswith(RETURNED) != (q.b == 0 and q.c < 0):
            raise AssertionError(("return detector", i))
        if steer and fixed.startswith(COMPLETED) != (q.a == 12 and q.c == 0):
            raise AssertionError(("C return detector", i))
        if 0 <= i <= 4:
            if (amount_b(fixed), amount(fixed, pair=True)) != (q.b, q.c):
                raise AssertionError(("live registers", i))
            parity = int(fixed[18])
        else:
            parity = int(moving_q) ^ (1-bit)
        if parity != q.c % 2:
            raise AssertionError(("C parity", i))
        b = int("1" in inputs)-2*stored(fixed)
        c = int(gate if report & 1 else strip[-27])
        if steer and report & 1:
            if int(fixed[19]) != (q.c > 0):
                raise AssertionError(("C direction", i))
            if fixed[19] == "0":
                c = -c
        nxt = advance(current)
        if (q.b-b, q.c-c) != (nxt.registers.b, nxt.registers.c):
            raise AssertionError(("debit wires", i))
        if nxt.memory != bool(report and gate == "0"):
            raise AssertionError(("control write", i))
        records.append(Record(i, q, report, b, c))
        current = nxt
    return records


class CarryTrial(NamedTuple):
    second: int
    fourth: int
    amounts: tuple
    reports: tuple


def carry_trial(bit, second=None, fourth=None, backend="auto"):
    """Set the tick-65 answer and optionally the enabled tick-193 answer.

    Independently check the two single-cell control flips at tick 128.
    The fourth debit is zero when B has stayed negative, even if the
    unqualified gate site is high.
    """
    return _feedback_trial(bit, second, fourth, backend, steer=False, down=0)


class SteerTrial(NamedTuple):
    second: int
    down: int
    fourth: int
    amounts: tuple
    reports: tuple


def steer_trial(bit, second=None, fourth=None, backend="auto", *, down=0):
    """The six proved trials. On the unit branch, vary independently
    site 19 on tick 192 (down) and site 9 on tick 193 (fourth). The
    second gate can instead send the unit branch past the C station.
    """
    return _feedback_trial(bit, second, fourth, backend, steer=True, down=_bit(down))


def _feedback_trial(bit, second, fourth, backend, *, steer, down):
    build = steer_install if steer else carry_install
    read = steer_decode if steer else carry_decode
    x = build(bit, backend=backend)
    s = bit if second is None else _bit(second)
    u = (1 if steer else 1-bit) if fourth is None else _bit(fourth)
    if steer and ((bit and not s) or (s and (down or not u))):
        raise ValueError("Steer interventions require the enabled unit branch")
    levels = (1, s, None, None if s else u)
    amounts, reports = [], []
    for i in range(5):
        raw = cone(x, 0, 76)
        pair = amount_b(raw), amount(raw, pair=True)
        amounts.append(pair)
        q = State((-i) % 16, *pair, 0)
        if read_flags(raw) != q.tag() or read(x).registers != q:
            raise AssertionError(("station reading", i))
        reports.append(q.tag())
        if i == 4:
            break
        if i == 2:
            if (x[20], x[26]) != (s, 1-s):
                raise AssertionError("wrong carry pair")
            for j in (20, 26):
                _, (changed,) = sample(x, [(64, 0, 76)], backend, flip=(0, j))
                if amount_b(changed) != -2*(1-s):
                    raise AssertionError(("carry flip", j))
        if i == 3 and steer and not s:
            if x[19] != 0:
                raise AssertionError("unexpected C direction")
            if down:
                pos = 19-x.start
                x = Row(x.data[:pos]+"1"+x.data[pos+1:], x.start, x.left, x.right)
                if read(x).registers != q:
                    raise AssertionError("direction changed the current registers")
        gate = x[8] ^ (x[9] | x[10])
        level = levels[i]
        flip = (1, 9) if level is not None and gate != level else None
        lo, stop = -512+64*(i+1), 108+64*(i+1)
        windows = [(1, 9, 1)] + [(t, 0, 11) for t in range(1, TICKS)]
        windows.append((TICKS, lo, stop-lo))
        _, data = sample(x, windows, backend, flip=flip)
        if int(data[0]) != gate or any(map(read_flags, data[1:-1])):
            raise AssertionError(("gate or marker", i))
        if (i == 1 and gate != bit) or (i == 3 and gate != (s or 1-bit)):
            raise AssertionError(("unexpected control level", i))
        x = Row(data[-1], lo)
    delta = (1 if steer and not down else -1) * (not s and u)
    expected = [(0, 1+bit), (0, bit), (-1, bit-s), (-2*s, bit-s-1),
                (-2*s-1, bit-s-1+delta)]
    if amounts != expected:
        raise AssertionError((amounts, expected))
    if cone(x, -256, 0) != cone(CLOCK, -256, 0) or raw[:2] != "11":
        raise AssertionError("terminal clock disagrees")
    if steer:
        if raw.startswith(COMPLETED) != (not s and not down and bool(u)):
            raise AssertionError("wrong completion event")
        return SteerTrial(s, down, u, tuple(amounts), tuple(reports))
    return CarryTrial(s, int(not s and u), tuple(amounts), tuple(reports))


def choice_install(x, y, y_first=0, backend="auto"):
    """Two independent unary inputs and a separately chosen starting PC."""
    from research.two_feedback.overview.two_feedback import PACKETS
    from research.two_feedback.overview.two_feedback_compile import compact, fast
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    g = _bit(y_first)
    qs = []
    for k in range(max(x, y)):
        qs.extend((f"{int(k < x)}{int(y <= k)}", "01"))
    tape = compact(qs, 12+48*len(qs), backend=backend)
    if tape is None:
        tape = fast(qs, 12+81640*len(qs), backend=backend)
    return Row(tape + f"{PACKETS[1-g]:0102b}"[::-1], -66*(len(tape)//72), "10")


def choice_indexed(x, y, y_first=0, backend="auto"):
    """Put one timing marker beyond the choice packet."""
    row = choice_install(x, y, y_first, backend)
    m = -row.start//66
    return Row(row.data+"0"*(12*m+36)+"1", row.start, row.left)


def choice_position(row):
    """Read width and elapsed ticks from the current marked row.

    Use from launch through the stop/sink decision. Any extra zero
    padding is harmless, and neither initial register is needed.
    """
    if "1" in row.right:
        raise ValueError("expected a blank right exterior")
    e = row.start+row.data.rindex("1")
    h = row.start+row.data.rindex("1", 0, e//2-row.start+1)
    m, rem = divmod(e-h-37, 12)
    t = e-(18*m+138)
    if rem not in (0, 2) or m < 12 or m % 8 != 4 or not 0 <= t <= 6*m-64:
        raise ValueError("invalid timing marker")
    return m, t


def choice_current(row, backend="auto"):
    """Return (instruction index, label, X, Y) at a marked checkpoint.

    Return None between checkpoints. The supplied row must include
    both positive fronts and the current data window around the center.
    """
    m, t = choice_position(row)
    k, s = divmod(t, 1040)
    c = 6*m-480*k
    if s in (0, 5, 6, 7):
        return 4*k+max(0, s-4), *choice_decode(row, c, backend)
    if s == 8 and not (row[c-8] or row[c-1]):
        return 4*k+4, ("sink" if row[c+76] else "stop"), 0, 0
    return None


def _choice_read(bit):
    """Read the current label and the two unary flags at a checkpoint."""
    phase = bit(27)+2*bit(28)
    age = (0, 5, 6, 7)[phase]
    g = bit((74, 73, 74, 75)[phase]) ^ (phase & 1)
    x_live = bit((-13, -9, -9, -8)[phase]) ^ (phase == 3)
    y_live = 1-bit((-11, -7, -5, -2)[phase])
    label = ("entry", "test", "spare", "other")[phase] + "XY"[g]
    if phase >= 2:
        label += "+" if (y_live if g else x_live) else "0"
    return age, label, g, x_live, y_live


def choice_decode(row, center, backend="auto"):
    """Bounded snapshot decoder. No current phase or counters are supplied."""
    age, label, g, xp, yp = _choice_read(lambda j: row[center+j])
    windows = [(1040*k-age, center-480*k-13, 3) for k in range(1, center//480)]
    lanes = [(xp, yp)]
    if windows:
        _, trace = sample(row, windows, backend)
        lanes.extend((int(bits[0]), 1-int(bits[2])) for bits in trace)
    x, y = (next((k for k, bits in enumerate(lanes) if not bits[i]), len(lanes))
            for i in (0, 1))
    if age == 5:
        x, y = x+g, y+1-g
    if age in (6, 7):
        if g:
            x, y = x+(age == 6), max(0, y-1)
        else:
            x, y = max(0, x-1), y+(age == 6)
    return label, x, y


class ChoicePass(NamedTuple):
    tick: int
    center: int
    x_live: int
    y_live: int
    selector: int
    output: int | None
    labels: tuple


class ChoiceTrace(NamedTuple):
    passes: tuple
    hits: tuple


def choice_replay(row, edit=None):
    """Watch an uninterrupted board. edit=(pass, late) flips one site.

    The selector and the output are reported after any specified change.
    The fixed detector is checked at every tick through the permanent pin.
    """
    from research.two_feedback.overview.two_feedback import MASK, PACKETS
    from research.two_feedback.parity.two_feedback_parity import DETECTOR
    total, rem = divmod(-row.start, 66)
    width = len(row.data)
    if (rem or total < 6 or width not in (72*total+102, 84*total+139)
            or row.left != "10" or row.right != "0"):
        raise ValueError("invalid choice board")
    if edit is not None:
        k, late = edit
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected a nonnegative pass")
        edit = k, _bit(late)
    end = 13*total+27
    lo = -64-end
    z = int(cone(row, lo, row.start+width)[::-1], 2)
    hits, visits = [], []
    active, expected = True, None
    for t in range(end+1):
        if active:
            k, dt = divmod(t, 1040)
            c = 6*total-480*k
            j = c-lo-t
            if dt in (0, 5, 6, 7):
                age, label, g, a, b = _choice_read(lambda i: (z >> (j+i)) & 1)
                if dt == 0:
                    if (z >> j) & MASK != PACKETS[1-g] or (expected is not None and expected != g):
                        raise AssertionError(("packet", k))
                    xp, yp, selector, labels = a, b, g, []
                if (age, a, b, g) != (dt, xp, yp, selector):
                    raise AssertionError(("command", k, dt))
                labels.append(label)
            if dt == 4:
                if (z >> (j+72)) & 1 != selector:
                    raise AssertionError(("selector", k))
                if edit == (k, 0):
                    selector ^= 1
                    z ^= 1 << (j+72)
            if dt == 7 and not (xp or yp):
                visits.append(ChoicePass(t-dt, c, xp, yp, selector, None, tuple(labels)))
                active = False
            if dt == 524:
                expected = (z >> (j-168)) & 1
                if expected != (1-yp if selector else xp):
                    raise AssertionError(("choice", k))
                if edit == (k, 1):
                    expected ^= 1
                    z ^= 1 << (j-168)
                visits.append(ChoicePass(t-dt, c, xp, yp, selector, expected, tuple(labels)))
        if ((z >> (-64-lo-t)) & ((1 << 137)-1)) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    if active:
        raise AssertionError("missing terminal clock")
    if edit is not None and edit[0] >= len(visits)-1:
        raise ValueError("edit must select an active pass")
    return ChoiceTrace(tuple(visits), tuple(hits))


def ferry_install(x, y, y_first=0, backend="auto"):
    """Pair the unary heights, then keep two physical inversion slots per transfer."""
    return _transfer_install(x, y, y_first, backend, ())


def _transfer_install(x, y, y_first, backend, turns):
    # A turn omits the second inversion when this much height remains.
    from research.two_feedback.overview.two_feedback import PACKETS
    from research.two_feedback.overview.two_feedback_compile import compact, fast
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    g = _bit(y_first)
    n, s = max(x, y), x+y
    qs = []
    for k in range(n):
        if k <= min(x, y):
            qs.extend((f"{int(k < x)}{int(y <= k)}", "01"))
        else:
            qs.extend(("10", "01" if n-k in turns else "10"))
    m = 176*s+12
    tape = compact(qs, m-80*n, backend=backend)
    if tape is None:
        m = 163360*s+20
        tape = fast(qs, m-80*n, backend=backend)
    data = tape+f"{PACKETS[1-g]:0102b}"[::-1]+"0"*(12*m+36)+"1"
    return Row(data, -66*m, "10")


def _ferry_amount(row, c, s, k, age, backend, *, now_four=False, coming=False):
    # Read each rail up to its first absent unit. At a pay checkpoint
    # count from the next launch, then undo just the pending increment.
    if now_four and age == 4:
        def next_bit(j):
            return row[c+j-1] ^ (row[c+j] | row[c+j+1])
        lanes = [(next_bit(-9), 1-next_bit(-7))]
    elif coming or age in (4, 524, 525):
        c -= 480
        k += 1
        age -= 1040
        lanes = []
    elif age == 5:
        lanes = [(row[c-9], 1-row[c-7])]
    else:
        lanes = [(row[c-13], 1-row[c-11])]
    # No rail can exceed the original sum less the elapsed passes.
    stop = min(c//480, s-k+1)
    windows = [(1040*i-age, c-480*i-13, 3) for i in range(len(lanes), stop)]
    if windows:
        _, trace = sample(row, windows, backend)
        lanes.extend((int(bits[0]), 1-int(bits[2])) for bits in trace)
    x, y = (next((i for i, bits in enumerate(lanes) if not bits[j]), len(lanes))
            for j in (0, 1))
    r = max(x, y)
    return x, y, r, max(0, 2*k+r-s)


def ferry_current(row, backend="auto"):
    """Decode (label, X, Y) on a current marked row, or None between instructions."""
    m, t = choice_position(row)
    s = m//176 if m % 16 == 12 else m//163360
    k, age = divmod(t, 1040)
    c = 6*m-480*k
    if age == 8:
        if row[c-8] or row[c-1]:
            return None
        q = 2*k-s
        return ("sink", 0, q) if row[c+76] else ("stop", q, 0)
    if age not in (0, 5, 524):
        return None
    x, y, r, q = _ferry_amount(row, c, s, k, age, backend)
    if age == 524:
        if not q:
            return None
        g = row[c-168] ^ (1-row[c-252])
        return ("payY", r, q-1) if g else ("payX", q-1, r)
    if age == 0:
        g = row[c+74]
        if not q:
            return "first"+"XY"[g], x, y
        return ("moveY", r, q) if g else ("moveX", q, r)
    if q:
        return None
    g = 1-row[c+73]
    label = "second"+"XY"[g]+("+" if (y if g else x) else "0")
    return label, max(0, x-(not g)), max(0, y-g)


def scale_install(x, y, y_first=0, backend="auto"):
    """Reserve a second transfer by doubling only the initial surplus."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    return ferry_install(x+max(0, x-y), y+max(0, y-x), y_first, backend)


def scale_current(row, backend="auto"):
    """Present-row observer for the shared DECJZ X and the two arithmetic paths."""
    m, t = choice_position(row)
    s = m//176 if m % 16 == 12 else m//163360
    k, age = divmod(t, 1040)
    c = 6*m-480*k
    if age == 8:
        if row[c-8] or row[c-1]:
            return None
        q = 2*k-s
        return ("sink", q, 0) if row[c+76] else ("stop", 0, q//2)
    if age not in (0, 4, 5, 524, 525) or (age == 4 and row[c-12]):
        return None
    x, y, r, q = _ferry_amount(row, c, s, k, age, backend)
    if age == 4:
        if q == r+2:
            return ("branch", 0, r+1) if row[c+74] else ("branch", r+1, 0)
        return None
    if age == 525:
        g = row[c-167] ^ row[c-247]
        return ("again", q-r-1, r) if q > r and g else None
    if age == 524:
        if not q:
            return None
        g = row[c-168] ^ (1-row[c-252])
        if q > r:
            return ("twice", q-r-2, r) if g else ("copy", r, (q-r)//2-1)
        t = (r-q)//2
        return ("payY", t, q-1) if g else ("payX", q-1, t)
    g = row[c+74] if age == 0 else 1-row[c+73]
    if not q:
        x, y = x-max(0, x-y)//2, y-max(0, y-x)//2
        if age == 0:
            return "first"+"XY"[g], x, y
        label = "second"+"XY"[g]+("+" if (y if g else x) else "0")
        return label, max(0, x-(not g)), max(0, y-g)
    if age == 5:
        return ("takeY", 0, q) if q == r and g else None
    if q > r:
        return ("takeY", q-r, r) if g else ("takeX", r, (q-r)//2)
    t = (r-q)//2
    return ("moveY", t, q) if g else ("moveX", q, t)


def scale_replay(row, edit=None, backend="auto", *, flip=False):
    """A pay edit changes direction. flip reverses only the later X-zero output."""
    return _transfer_replay(row, edit, backend, scaled=True, flip=flip)


def loop_install(x, y, y_first=0, backend="auto"):
    """Reserve 2*|x-y|**2 further passes on the larger unary rail."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    return ferry_install(x+2*max(0, x-y)**2, y+2*max(0, y-x)**2, y_first, backend)


def loop_pass(x, y, q, late):
    """Pass with both amounts q at the outbound (0) or home (1) INC."""
    if (any(not isinstance(i, int) or i < 0 for i in (x, y, q))
            or 2*q+2 > abs(x-y)):
        raise ValueError("balanced control requires 0 <= 2*q <= abs(x-y)-2")
    w = 2*q+1
    return max(x, y)+2*(x-y)**2-(2*w*w+q+(1-_bit(late))*w+1)


def alt_install(x, y, y_first=0, backend="auto"):
    """Put one direction change before each return to the common X test."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    turns = {2*w*w+1 for w in range(1, abs(x-y))}
    return _transfer_install(x+2*max(0, x-y)**2, y+2*max(0, y-x)**2, y_first, backend, turns)


def alt_pass(x, y, q):
    """Pass whose +4 selector chooses a give INC with both registers q."""
    return loop_pass(x, y, q, False)+q


def _loop_stage(x, y, h, p, *, alternate):
    # Inverse of the quadratic clock, including the initial comparison.
    if not p:
        return "first", min(x, y)+isqrt(max(0, x-y)//2), min(x, y)+isqrt(max(0, y-x)//2)
    k = isqrt(h//2)
    v = h-2*k*k
    if alternate and v < 2*k and k != isqrt((h+p)//2):
        return ("give" if v % 2 else "move"), v//2, k-v//2-1
    if v < k:
        return ("collect" if k == isqrt((h+p)//2) else "home"), v, k-v-1
    if v < 2*k:
        return "cross", v-k, 2*k-v-1
    if v <= 3*k:
        return "back", v-2*k, 3*k-v
    return "out", v-3*k-1, 4*k+1-v


def loop_current(row, backend="auto"):
    """Observe the current arithmetic round without initial counters or a clock."""
    return _iter_current(row, backend, alternate=False)


def alt_current(row, backend="auto"):
    """Read the alternating program using the shared marked row format."""
    return _iter_current(row, backend, alternate=True)


def _iter_current(row, backend, *, alternate):
    m, t = choice_position(row)
    s = m//176 if m % 16 == 12 else m//163360
    k, age = divmod(t, 1040)
    c = 6*m-480*k
    if age == 8:
        if row[c-8] or row[c-1]:
            return None
        return ("sink" if row[c+76] else "stop"), 0, 0
    if age not in (0, 4, 5, 524, 525):
        return None
    job = _ferry_amount(row, c, s, k, age, backend, now_four=True)
    stage, r, u = _loop_stage(*job, alternate=alternate)
    if age == 525:
        if stage != "out":
            return None
        _, (wire,) = sample(row, [(515, c-406, 1)], backend)
        return ("twice", 2*u+1, r) if wire == "1" else None
    if age == 524:
        g = row[c-168] ^ (1-row[c-252])
    elif age == 5:
        g = 1-row[c+73]
    else:
        g = row[c+74]

    def orient(pc, a, b):
        label = pc+"XY"[g] if pc != "branch" else pc
        return (label, b, a) if g else (label, a, b)

    if age == 524:
        if stage == "collect":
            return orient("pay", u, r)
        if stage == "out":
            return orient("raise", r, (1+g)*u)
        if stage == "back" and u:
            return orient("refund", u-1, (1+g)*r)
        if stage == "cross":
            return orient("give", r, u)
        if stage == "home":
            return orient("keep", u, r)
        return None
    if age == 4:
        if stage in ("first", "give") or r:
            return None
        if stage in ("collect", "home", "move"):
            return orient("branch", u+1, 0)
        if stage == "out":
            return orient("relief", 0, (1+g)*(u+1))
        if stage == "back":
            return orient("crossStart", u, 0)
        return orient("homeStart", 0, u+1)
    if age == 5:
        if stage == "first":
            label = "second"+"XY"[g]+("+" if (u if g else r) else "0")
            return label, max(0, r-(not g)), max(0, u-g)
        if g and not r:
            if stage in ("collect", "home", "move"):
                return "pull", 0, u+1
            if stage == "out":
                return "relief2", 2*u+1, 0
        if g and stage == "back" and r:
            return "debit2", 2*r-1, u
        return None
    if stage == "first":
        return "first"+"XY"[g], r, u
    if stage in ("collect", "home"):
        return orient(stage, u+1, r)
    if stage == "out":
        return orient(stage, r, (1+g)*(u+1))
    if stage == "back":
        return orient(stage, u, (1+g)*r)
    if stage == "give":
        return orient("give", r, u)
    if stage == "move":
        if not r:
            return ("crossX", 0, u+1) if g else ("crossY", u+1, 0)
        return orient("cross", r, u+1)
    return orient(stage, r, u+1)


def loop_replay(row, controls=(), backend="auto"):
    """Follow the iterated table, optionally reversing balanced INCs by pass number."""
    return _iter_replay(row, controls, backend, alternate=False)


def alt_replay(row, controls=(), backend="auto"):
    """Complement +4 selectors only on the listed active post-comparison passes."""
    return _iter_replay(row, controls, backend, alternate=True)


def _iter_replay(row, controls, backend, *, alternate):
    edits = tuple(controls)
    if any(not isinstance(i, int) or i < 0 for i in edits) or len(set(edits)) != len(edits):
        raise ValueError("expected distinct nonnegative passes")
    return _transfer_replay(row, None, backend, scaled=False, flip=False,
                            controls=set(edits), alternate=alternate)


def _tri(w):
    return w*(w+1)//2


def _tri_root(h):
    return (isqrt(8*h+1)-1)//2


def rate_install(x, y, y_first=0, backend="auto"):
    """Pairs in X and triples in Y, using one pass per group."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    turns = {_tri(w)+1 for w in range(1, abs(x-y))}
    return _transfer_install(x+_tri(max(0, x-y)), y+_tri(max(0, y-x)), y_first, backend, turns)


def rate_pass(x, y, q):
    """Pass where assigning the selector preserves amounts 2q and 3q."""
    if (any(not isinstance(i, int) or i < 0 for i in (x, y, q))
            or 2*q+2 > abs(x-y)):
        raise ValueError("expected 0 <= 2*q <= abs(x-y)-2")
    return max(x, y)+_tri(abs(x-y))-_tri(2*q+1)-q-1


def _rate_stage(x, y, h, p):
    if not p:
        return ("first", min(x, y)+_tri_root(max(0, x-y)),
                min(x, y)+_tri_root(max(0, y-x)))
    k = _tri_root(h)
    r = h-_tri(k)
    if k == _tri_root(h+p):
        return "collect", r, k-r-1
    return "move", r, k-r


def _ferry_closed(row, c, age):
    """Check the two terminal flags at age eight from ages six, seven or eight."""
    def flag(j):
        cells = [row[i] for i in range(c+j-(8-age), c+j+(8-age)+1)]
        for _ in range(8-age):
            cells = [a ^ (b | d) for a, b, d in zip(cells, cells[1:], cells[2:])]
        return cells[0]

    return not (flag(-8) or flag(-1))


def rate_current(row, backend="auto"):
    """Read the present two-to-three transfer configuration or an intermediate tick."""
    m, t = choice_position(row)
    s = m//176 if m % 16 == 12 else m//163360
    k, age = divmod(t, 1040)
    c = 6*m-480*k
    if age not in (0, 4, 5, 6, 7, 8, 524, 525, 526):
        return None
    if age in (6, 7, 8):
        # Look only far enough to see both terminal flags at age eight.
        if _ferry_closed(row, c, age):
            if age == 8:
                return ("sink" if row[c+76] else "stop"), 0, 0
            return None
        if age == 8:
            return None
    future = age in (6, 7, 524, 525, 526)
    job = _ferry_amount(row, c, s, k, age, backend, now_four=True, coming=future)
    stage, r, u = _rate_stage(*job)
    if age == 524:
        g = row[c-168] ^ (1-row[c-252])
    elif future:
        if age in (6, 7) and (stage != "move" or u):
            return None
        if age in (525, 526) and (stage == "first" or stage == "move" and not u):
            return None
        _, (wire,) = sample(row, [(1040-age, c-406, 1)], backend)
        g = int(wire)
    elif age == 5:
        g = 1-row[c+73]
    else:
        g = row[c+74]

    def orient(pc, a, b):
        label = pc+"XY"[g] if pc != "branch" else pc
        return (label, b, a) if g else (label, a, b)

    if age in (6, 7):
        if g:
            return ("skipY", 0, 3*r+2) if age == 6 else ("skip3", 0, 3*r+1)
        return None
    if age >= 524:
        delta = age-524
        if stage == "collect":
            if delta == 2:
                return ("pay3", r, 3*u+2) if g else None
            return orient("pay" if not delta else "pay2", (2+g)*u+delta, r)
        if stage == "move" and u:
            # The final payment already toggled the next packet.
            g ^= r == 0
            if delta == 2:
                return ("add3", 2*r, 3*(u-1)+2) if not g else None
            return orient("add" if not delta else "add2", (2+g)*r, (3-g)*(u-1)+delta)
        return None
    if stage == "first":
        if age == 0:
            return "first"+"XY"[g], r, u
        if age == 5:
            label = "second"+"XY"[g]+("+" if (u if g else r) else "0")
            return label, max(0, r-(not g)), max(0, u-g)
        return None
    if age == 0:
        if stage == "collect":
            return orient("collect", (2+g)*(u+1), r)
        if u and not r:
            g ^= 1
        return orient("pull" if u else "start", (2+g)*r, (3-g)*u)
    if not r and (stage == "collect" or u):
        w = u+(stage == "collect")
        if age == 4:
            return orient("branch", (2+g)*w, 0)
        return ("other", 0, 3*w) if g else ("skipX", 2*w-1, 0)
    if stage == "move" and r:
        if age == 4:
            return orient("debit", (2+g)*r-1, (3-g)*u)
        if g:
            return "debit3", 2*u, 3*r-2
    return None


def rate_replay(row, assignments=(), backend="auto"):
    """Assign a bit at each specified (pass, value) in the two-to-three program."""
    settings = {}
    for k, v in assignments:
        if not isinstance(k, int) or k < 0 or k in settings:
            raise ValueError("expected distinct nonnegative passes")
        settings[k] = _bit(v)
    return _transfer_replay(row, None, backend, scaled=False, flip=False,
                            controls=set(settings), assignments=settings)


def bits_input(word, offset=0):
    """Choose the two counters for a chronological sequence of shared X-zero outcomes."""
    if not isinstance(word, str) or not word or set(word) - {"0", "1"}:
        raise ValueError("expected a nonempty binary word")
    if not isinstance(offset, int) or offset < 0:
        raise ValueError("expected a natural offset")
    d = 1
    for i in range(len(word)-1, 0, -1):
        d = 2*d + (word[i] != word[i-1])
    return (offset+d, offset) if word[0] == "1" else (offset, offset+d)


def bits_install(x, y, y_first=0, backend="auto"):
    """Program the odd prefixes of the input difference, omitting its leading one."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    turns, w = set(), abs(x-y)
    while w > 1:
        if w % 2:
            turns.add(w)
        w //= 2
    return _transfer_install(x+2*max(0, x-y), y+2*max(0, y-x), y_first, backend, turns)


def ruler_mark(h):
    """Fixed automatic command at remaining height h, independent of both inputs."""
    if not isinstance(h, int) or h < 0:
        raise ValueError("expected a natural height")
    if h <= 1 or h % 2 == 0:
        return False
    k = (h+1)//2
    return (k & -k).bit_length() % 2 == 1


def ruler_install(x, y, y_first=0, backend="auto"):
    """Use the first 2*abs(x-y) commands of one fixed tape, read backwards."""
    if not isinstance(x, int) or not isinstance(y, int) or min(x, y) < 0:
        raise ValueError("expected two natural counters")
    turns = {h for h in range(3, 2*abs(x-y), 2) if ruler_mark(h)}
    return _transfer_install(x+2*max(0, x-y), y+2*max(0, y-x), y_first, backend, turns)


def _bits_round(d, h):
    while h <= 2*(d//2):
        d //= 2
    return d


def _ruler_bias(h, p):
    if not h or h > 2*p:
        return 0
    w = _bits_round((h+p)//3, h)
    return (w.bit_count() ^ ((h+1)//2).bit_count()) & 1


class RulerEntry(NamedTuple):
    groups: int
    tick: int
    selector_site: int
    word: str


def ruler_library(row, backend="auto"):
    """Read all overlapping strings directly from one run's two physical wires."""
    m, t = choice_position(row)
    if t:
        raise ValueError("expected an initial row")
    _, x, y = ruler_current(row, backend)
    d = abs(x-y)
    n = max(x, y)+2*d
    if not d:
        return ()
    windows = [(1040*(n-2*w)+4, 6*m-480*(n-2*w)+72, 3) for w in range(1, d+1)]
    _, wires = sample(row, windows[::-1], backend)
    entries, words = [], [""]
    for w, ((tick, site, _), pair) in enumerate(zip(windows, reversed(wires), strict=True), 1):
        if pair[0] != pair[2]:
            raise AssertionError(("selector and occupied side differ", w))
        word = pair[0]+words[w//2]
        words.append(word)
        entries.append(RulerEntry(w, tick, site, word))
    return tuple(reversed(entries))


def _bits_stage(x, y, h, p):
    if not p:
        return ("first", min(x, y)+max(0, x-y)//3, min(x, y)+max(0, y-x)//3)
    if h == 0:
        return "done", 0, 0
    d = (h+p)//3
    if h > 2*d:
        return "collect", h-2*d-1, 3*d-h-1
    w = _bits_round(d, h)
    k = w//2
    if h == 2*w:
        return "begin", w, 0
    if w % 2 == 0:
        if h > 3*k:
            return "even", h-3*k-1, 4*k-h-1
        if h == 3*k:
            return "restore", k-1, 0
        return "back", h-2*k-1, 3*k-h-1
    if h % 2 == 0:
        return "odd", (h-2*k-2)//2, (4*k+2-h)//2-1
    return "second", (h-2*k-1)//2, (4*k+1-h)//2


def _bits_table():
    # The tuple gives a register, then one INC target or the nonzero
    # and zero targets of a DECJZ. Suffixes name the active side.
    table = {
        "branch": (0, "takeX", "other"), "other": (1, "takeY", "sink"),
        "take3": (1, "pairY", "sink"), "debit3": (1, "addY", "sink"),
        "pay3": (1, "collectY"), "add3": (1, "scanX"),
        "undo3": (1, "putX", "sink"), "put3": (1, "backY"),
    }
    for g, a, b, end in ((0, "X", "Y", "stop"), (1, "Y", "X", "sink")):
        table.update({
            "first"+a: (g, "second"+a+"+", "second"+a+"0"),
            "second"+a+"+": (1-g, "first"+b, "pay"+b),
            "second"+a+"0": (1-g, "pay"+a, end),
            "pay"+a: (g, "pay2"+a),
            "pay2"+a: (g, "pay3" if g else "collectX"),
            "collect"+a: (1-g, "pay"+a, "branch"),
            "scan"+a: (g, "take"+a, "back"+a),
            "take"+a: (g, "take3" if g else "pairX", "sink"),
            "pair"+a: (g, "debit"+a, "check"+a),
            "debit"+a: (g, "debit3" if g else "addX", "sink"),
            "add"+a: (1-g, "add2"+a),
            "add2"+a: (1-g, "scanY" if g else "add3"),
            "check"+a: (1-g, "replace"+a, end),
            "replace"+a: (1-g, "collect"+b),
            "back"+a: (1-g, "undo"+a, "collect"+a),
            "undo"+a: (1-g, "putY" if g else "undo3", "sink"),
            "put"+a: (g, "put2"+a),
            "put2"+a: (g, "put3" if g else "backX"),
        })
    return table


_BITS_TABLE = _bits_table()
_BITS_AGES = (0, 4, 5, 6, 7, 8, 9, 10, 524, 525, 526, 527)


def _bits_source(stage, r, u, g):
    """Launch configuration and local times of at most ten more instructions."""
    a, b = 2+g, 3-g
    pay = (524, 525, 526) if g else (524, 525)
    credit = (524, 525) if g else (524, 525, 526)
    head = (4, 5) if g else (4,)
    more = (8, 9, 10) if g else (8, 9)

    def orient(label, s, t, times):
        return (label+"XY"[g], [t, s] if g else [s, t], times)

    if stage == "first":
        if not (r or u):
            times = (5, 8)
        elif r and u:
            times = (5,)
        else:
            times = (5, 524, 525, 526) if r else (5, 524, 525)
        return "first"+"XY"[g], [r, u], times
    if stage == "collect":
        return orient("collect", a*(u+1), r+1, pay)
    if stage == "begin":
        times = (4, 5, 6, 7) if g else (4, 5)
        if r % 2 == 0:
            times += more+credit
        return orient("collect", a*r, 0, times)
    if stage == "even":
        return orient("scan", a*2*(r+1), b*(u+1), head+more+credit)
    if stage == "odd":
        return orient("scan", a*(2*r+1), b*(u+1), head)
    if stage == "second":
        times = head+credit if r else ((4, 524) if u else ())
        return orient("pair", a*2*r, b*u, times)
    if stage == "restore":
        times = (4, 5) if g else (4, 5, 6)
        return orient("scan", 0, b*(r+1), times+pay+(527,))
    if stage == "back":
        times = () if g else (4,)
        return orient("undo", a*(u+1), b*(r+1)-1, times+pay+(527,))
    return orient("check", 0, 0, (8,))


def bits_current(row, backend="auto"):
    """Decode a marked row. The bounded label table starts from this pass alone."""
    return _bits_current(row, backend, automatic=False, restart=None)


def ruler_current(row, backend="auto", *, restart=None):
    """Decode one automatic tape row, optionally from a chosen group-count restart."""
    if restart is not None and (not isinstance(restart, int) or restart <= 0):
        raise ValueError("expected a positive restart group count")
    return _bits_current(row, backend, automatic=True, restart=restart)


_BYPASS_TABLE = {
    label: action for label, action in _BITS_TABLE.items()
    if label not in ("put2X", "put2Y", "put3")
}
_BYPASS_TABLE.update({
    "backY": (0, "undoY", "single"), "putY": (1, "backY"),
    "putX": (0, "put2"), "put2": (0, "backX"),
    "single": (1, "unitPair", "backY"), "unitPair": (1, "supply", "checkY"),
    "supply": (0, "supply2"), "supply2": (0, "single"),
})


def _bypass_source(stage, r, u, g, d, h):
    # An exact preceding division left single Y units in place of triples.
    if g and stage == "back":
        return "undoY", [2*r+1, u+1], (524, 527)
    if g and stage in ("begin", "even", "odd", "second", "restore"):
        w = _bits_round(d, h)
        single = _bits_round(d, 2*w+1) == 2*w
        if stage == "restore":
            return "single" if single else "scanY", [2*(r+1), 0], (4, 5, 524, 527)
        if single:
            if stage == "begin":
                return "single", [0, r], (8, 524, 525) if r % 2 == 0 else ()
            if stage == "even":
                return "single", [2*(u+1), 2*(r+1)], (8, 524, 525)
            if stage == "odd":
                return "single", [2*(u+1), 2*r+1], ()
            times = (524, 525) if r else ((4, 524) if u else ())
            return "unitPair", [2*u, 2*r], times
    return _bits_source(stage, r, u, g)


def bypass_current(row, backend="auto"):
    """Decode the program that bypasses the X test on exact Y quotients."""
    return _bits_current(row, backend, automatic=True, restart=None, bypass=True)


def _bits_current(row, backend, *, automatic, restart, bypass=False):
    m, t = choice_position(row)
    s = m//176 if m % 16 == 12 else m//163360
    k, age = divmod(t, 1040)
    c = 6*m-480*k
    if age not in _BITS_AGES:
        return None
    if 6 <= age <= 8:
        if _ferry_closed(row, c, age):
            if age == 8:
                return ("sink" if row[c+76] else "stop"), 0, 0
            return None
    x, y, h, p = _ferry_amount(row, c, s, k, age, backend, now_four=True, coming=age >= 6)
    if restart is not None:
        if h+(age >= 6) > 2*restart or p == 0 or 3*restart > h+p:
            raise ValueError("outside this restart's binary rounds")
        p = 3*restart-h
    bias = _ruler_bias(h, p) if automatic else 0
    if age >= 6:
        if not p:
            return None
        _, (wire,) = sample(row, [(1040-age, c-406, 1)], backend)
        g = int(wire) ^ bias
        if p == 1:
            # Either first PC produces the same payment after the comparison.
            w = (h+1)//3
            stage, r, u = ("first", w, 0) if g else ("first", 0, w)
            g = 0
        else:
            stage, r, u = _bits_stage(x, y, h+1, p-1)
            g ^= stage == "second" and r == 0 and u > 0
    else:
        stage, r, u = _bits_stage(x, y, h, p)
        g = (1-row[c+73] if age == 5 else row[c+74]) ^ bias
    if bypass:
        source = _bypass_source(stage, r, u, g, (h+p)//3, h+(age >= 6))
        return _at_age(*source, age, _BYPASS_TABLE)
    return _at_age(*_bits_source(stage, r, u, g), age, _BITS_TABLE)


def _at_age(label, registers, times, age, table):
    if age == 0:
        return label, *registers
    if age not in times:
        return None
    for dt in times:
        reg, *targets = table[label]
        if len(targets) == 1:
            registers[reg] += 1
            label = targets[0]
        elif registers[reg]:
            registers[reg] -= 1
            label = targets[0]
        else:
            label = targets[1]
        if age == dt:
            return label, *registers


def bypass_code(word, tail=1):
    """Encode chronological data in octal digits 5 and 6 above a positive tail."""
    if not isinstance(word, str) or set(word) - {"0", "1"}:
        raise ValueError("expected a binary word")
    if not isinstance(tail, int) or tail <= 0:
        raise ValueError("expected a positive terminal magnitude")
    d = tail
    for b in reversed(word):
        d = 8*d+5+int(b)
    return d


def bypass_times(word, bit, tail=1):
    """Predict all common instruction times through the return to tail."""
    d = w = bypass_code(word, tail)
    e = _bit(bit)
    visits = [0]
    for b in map(int, word):
        if not (b and e):
            visits.append(2080*(d-w//2))
        if b or e:
            visits.append(2080*(d-w//4))
        w //= 8
        visits.append(2080*(d-w))
    return tuple(visits)


class BypassSymbol(NamedTuple):
    tick: int
    site: int
    match: int
    symbol: int


def bypass_symbols(row, tail=1, backend="auto"):
    """Recover the data from the equality wires on an immutable seed.

    Each probe's relative delay and site use only the remaining higher
    digits. Read both physical wires at this and the next two rounds.
    """
    if not isinstance(tail, int) or tail <= 0:
        raise ValueError("expected a positive terminal magnitude")
    m, t = choice_position(row)
    d, elapsed = _seed_position(m, t)
    if elapsed:
        raise ValueError("expected an initial bypass seed")
    site = 6*m-480*d+72
    e = row[site]
    windows = []
    w = d
    while w > tail:
        u = w//8
        if u < tail:
            raise ValueError("invalid terminal magnitude")
        for offset in (d-w+4*u+3, d-(2*u+1), d-u):
            windows.append((2080*offset, site-960*offset, 3))
        w = u
    if w != tail:
        raise ValueError("invalid terminal magnitude")
    if not windows:
        return ()
    _, data = sample(row, windows, backend)
    symbols = []
    for i in range(0, len(data), 3):
        front, middle, last = (raw[::2] for raw in data[i:i+3])
        if front[0] != front[1] or middle != str(1-e)*2 or last != str(e)*2:
            raise ValueError("bad bypass wires")
        match = int(front[0])
        symbols.append(BypassSymbol(*windows[i][:2], match, e ^ (1-match)))
    if bypass_code("".join(str(s.symbol) for s in symbols), tail) != d:
        raise ValueError("invalid bypass code")
    return tuple(symbols)


def bypass_seed(d, bit=0, backend="auto"):
    """Encode a positive magnitude and one bit into an immutable patch.

    Calibration ends at the first shared test. Its selector is the only
    site depending on bit. There are no further edits during the run.
    """
    if not isinstance(d, int) or d <= 0:
        raise ValueError("expected a positive magnitude")
    e = _bit(bit)
    base = ruler_install(0, d, 0, backend)
    m, age = -base.start//66, 1040*d+4
    lo = -66*m-age
    _, (data,) = sample(base, [(age, lo, 84*m+139+2*age)], backend)
    j = 6*m-480*d+72-lo
    if data[j] != "0":
        raise AssertionError("initial selector")
    return Row(data[:j]+str(e)+data[j+1:], lo, "10")


def _seed_position(m, t):
    s = m//176 if m % 16 == 12 else m//163360
    if not s or s % 3 or t < 1040*(s//3)+4:
        raise ValueError("expected a calibrated bypass seed or a later row")
    return s//3, t-1040*(s//3)-4


def bypass_seed_current(row, backend="auto"):
    """Read one seed row, including the new initial X-zero instruction."""
    m, t = choice_position(row)
    d, elapsed = _seed_position(m, t)
    if elapsed >= 1036:
        return bypass_current(row, backend)
    if elapsed+4 not in _BITS_AGES:
        return None
    c = 6*m-480*d
    if elapsed:
        _, (wire,) = sample(row, [(1036-elapsed, c-406, 1)], backend)
        g = int(wire)
    else:
        g = row[c+72]
    return _at_age(*_bits_source("begin", d, 0, g), elapsed+4, _BYPASS_TABLE)


def bypass_seed_replay(row, backend="auto"):
    """Follow the two immutable input choices with no runtime controls."""
    return _transfer_replay(row, None, backend, scaled=False, flip=False,
                            bits=True, automatic=True, bypass=True, immediate=True)


def bypass_replay(row, backend="auto", *, flip=False):
    """Read the full Bypass program on a ruler_install row.

    Optionally reverse the first shared selector after reading its
    operands. This intervention holds the current instruction fixed.
    """
    return _transfer_replay(row, None, backend, scaled=False, flip=False,
                            controls=set(), alternate=True, bits=True,
                            automatic=True, bypass=True, switch=flip)


def bits_replay(row, controls=(), backend="auto"):
    """Replay the binary rounds, reversing selectors on specified shared-test passes."""
    return _bits_replay(row, controls, backend, automatic=False, restart=None)


def ruler_replay(row, controls=(), backend="auto", *, restart=None):
    """Decode a complete run or its suffix from a specified master tape entry."""
    return _bits_replay(row, controls, backend, automatic=True, restart=restart)


def _bits_replay(row, controls, backend, *, automatic, restart):
    edits = tuple(controls)
    if any(not isinstance(i, int) or i < 0 for i in edits) or len(set(edits)) != len(edits):
        raise ValueError("expected distinct nonnegative passes")
    return _transfer_replay(row, None, backend, scaled=False, flip=False,
                            controls=set(edits), alternate=True, bits=True,
                            automatic=automatic, restart=restart)


class FerryVisit(NamedTuple):
    tick: int
    label: str
    x: int
    y: int


class FerryTrace(NamedTuple):
    visits: tuple
    hits: tuple


def ferry_replay(row, edit=None, backend="auto"):
    """Replay one uninterrupted physical run and decode each checkpoint.

    edit=k complements just the increment selector in pass k. The
    observer checks the fixed detector at every tick through the pin.
    """
    return _transfer_replay(row, edit, backend, scaled=False, flip=False)


def _transfer_replay(row, edit, backend, *, scaled, flip, controls=None, alternate=False,
                     assignments=None, bits=False, automatic=False, restart=None,
                     bypass=False, immediate=False, switch=False):
    from research.two_feedback.overview.two_feedback import MASK, PACKETS
    from research.two_feedback.parity.two_feedback_parity import DETECTOR
    loop = controls is not None
    first_pass = 0
    if immediate:
        observe = bypass_seed_current
    elif automatic:
        def observe(z, engine):
            return ruler_current(z, engine, restart=restart)

        if bypass:
            observe = bypass_current
        _, x, y = ruler_current(row, backend)
        delta = abs(x-y)
        passes = max(x, y)+2*delta
        if switch:
            if not delta:
                raise ValueError("equal inputs have no shared branch")
            controls.add(max(x, y))
        if restart is not None:
            if not isinstance(restart, int) or not 1 <= restart <= delta:
                raise ValueError("restart must lie between one and the input difference")
            first_pass = passes-2*restart
        for k in controls:
            if not 0 < passes-k <= 2*delta or (passes-k) % 2:
                raise ValueError("select an even-height master tape pass")
    elif bits:
        observe = bits_current
    elif assignments is not None:
        observe = rate_current
    elif loop:
        observe = alt_current if alternate else loop_current
    else:
        observe = scale_current if scaled else ferry_current
    ages = (0, 4, 5, 8, 524, 525) if scaled or loop else (0, 5, 8, 524)
    if assignments is not None:
        ages = (0, 4, 5, 6, 7, 8, 524, 525, 526)
    if bits:
        ages = _BITS_AGES
    reversed_test = False
    m, origin = choice_position(row)
    if immediate:
        _, elapsed = _seed_position(m, origin)
    else:
        elapsed = origin
    if (elapsed or row.start != -66*m-origin or row.left != "10"
            or len(row.data) != 84*m+139+2*origin):
        raise ValueError("invalid Ferry launch")
    if edit is not None and (not isinstance(edit, int) or edit < 0):
        raise ValueError("expected a nonnegative pass")
    end = 13*m+27-origin
    lo = -30*m-138+origin
    z = int(cone(row, lo, 18*m+139+origin)[::-1], 2)
    visits, hits = [], []
    pending = controls if loop else ({edit} if edit is not None else set())
    active, expected = True, None
    for t in range(end+1):
        if active:
            k, age = divmod(origin+t, 1040)
            c = 6*m-480*k
            j = c-lo-t
            if immediate and not t:
                g = (z >> (j+72)) & 1
                selected = 1-g
            elif age == 0:
                g = (z >> (j+74)) & 1
                if (z >> j) & MASK != PACKETS[1-g] or (expected is not None and g != expected):
                    raise AssertionError(("packet", k))
                selected = (z >> (j-11 if g else j-13)) & 1
            elif age == 4 and (z >> (j+72)) & 1 != g:
                raise AssertionError(("selector", k))
            elif age == 524:
                if (z >> (j-168)) & 1 != selected:
                    raise AssertionError(("branch", k))
                if k in pending and not alternate:
                    if assignments is None or assignments[k] != selected:
                        z ^= 1 << (j-168)
                expected = ((z >> (j-168)) & 1) ^ (1-((z >> (j-252)) & 1))
            if age in ages:
                q = None if k < first_pass else observe(Row(f"{z:b}"[::-1], lo+t), backend)
                if alternate and not automatic and age == 0 and k in pending:
                    if q[0].startswith("first") or not ((z >> (j-13)) & 1):
                        raise ValueError("select an active post-comparison pass")
                if age == 524 and k in pending:
                    if q is None:
                        raise ValueError("selected pass has no increment")
                    if assignments is not None:
                        if q[0] not in ("addX", "addY") or 3*q[1] != 2*q[2]:
                            raise ValueError("select an increment at balances 2q, 3q")
                        if q[0] != ("addX" if assignments[k] else "addY"):
                            raise AssertionError("wrong selected payment")
                    elif loop and (q[0][:-1] not in ("give", "keep") or q[1] != q[2]):
                        raise ValueError("select a balanced give or keep increment")
                    pending.remove(k)
                branch = q is not None and q[0] == "branch"
                if bits and not automatic and age == 4 and k in pending and not branch:
                    raise ValueError("select a shared X-zero test pass")
                if branch and (q[1] == 0) != g:
                    raise AssertionError(("zero test", k))
                if (branch and flip) or (alternate and age == 4 and k in pending):
                    pending.discard(k)
                    reversed_test = True
                    z ^= 1 << (j+72)
                    selected ^= 1
                    if k >= first_pass and observe(Row(f"{z:b}"[::-1], lo+t), backend) != q:
                        raise AssertionError("selector edit changed the current instruction")
                if q is not None:
                    visits.append(FerryVisit(t, *q))
                    active = q[0] not in ("stop", "sink")
        if ((z >> (-64-lo-t)) & ((1 << 137)-1)) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    if active:
        raise AssertionError("missing terminal decision")
    if flip and not reversed_test:
        raise ValueError("equal inputs have no shared branch")
    if pending:
        raise ValueError("selected pass has no selector")
    return FerryTrace(tuple(visits), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", type=int, default=1, help="C is 2m on date zero")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pair", action="store_true", help="use the 1+m pair with m=0 or 1")
    mode.add_argument("--carry", action="store_true", help="use the 1+m carry program")
    mode.add_argument("--steer", action="store_true", help="use signed feedback with C=1+m")
    mode.add_argument("--choice", type=int, metavar="Y",
                      help="run both counters with X=m, Y as supplied")
    mode.add_argument("--ferry", type=int, metavar="Y",
                      help="compare both inputs and transfer the residual")
    mode.add_argument("--scale", type=int, metavar="Y",
                      help="follow one transfer by a shared zero test and copy or doubling")
    mode.add_argument("--loop", type=int, metavar="Y",
                      help="repeat shared DECJZ X, copy or doubling down to one")
    mode.add_argument("--alternate", type=int, metavar="Y",
                      help="alternate copy and doubling at one shared DECJZ X")
    mode.add_argument("--rate", type=int, metavar="Y",
                      help="transfer pairs in X and triples in Y")
    mode.add_argument("--bits", type=int, metavar="Y",
                      help="divide the input difference by two at each shared test")
    mode.add_argument("--trace", metavar="WORD",
                      help="choose the binary program inputs for these X-zero bits with offset m")
    mode.add_argument("--ruler", type=int, metavar="Y",
                      help="read binary rounds on one fixed command background")
    mode.add_argument("--bypass", type=int, metavar="Y",
                      help="use single Y units after exact divisions")
    mode.add_argument("--seed", type=int, choices=(0, 1), metavar="BIT",
                      help="read an immutable Bypass seed starting at m groups")
    parser.add_argument("--symbols", metavar="WORD",
                        help="with --seed, read equality wires for WORD using tail m")
    parser.add_argument("--restart", type=int, metavar="W",
                        help="decode the ruler suffix starting at W groups")
    parser.add_argument("--library", action="store_true",
                        help="show all ruler strings from the physical selector bits")
    parser.add_argument("--set", dest="assignments", nargs=2, type=int, action="append",
                        metavar=("PASS", "BIT"), help="assign one balanced Rate selector")
    parser.add_argument("--controls", nargs="+", type=int, metavar="PASS",
                        help="reverse balanced Loop increments or Alternate, Bits and Ruler +4 selectors by pass")
    parser.add_argument("--flip-branch", action="store_true",
                        help="reverse only the first Scale or Bypass shared zero-test output")
    parser.add_argument("--redirect", type=int, metavar="PASS",
                        help="reverse one Ferry or Scale increment selector")
    parser.add_argument("--y-first", action="store_true", help="select Y first for the unary programs")
    parser.add_argument("--edit", nargs=2, type=int, metavar=("PASS", "LATE"),
                        help="change a Choice selector (0) or its result (1)")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--commands", type=int, default=4)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    if args.flip_branch and args.scale is None and args.bypass is None:
        parser.error("--flip-branch applies only to --scale or --bypass")
    if args.symbols is not None and args.seed is None:
        parser.error("--symbols applies only to --seed")
    if args.seed is not None and args.y_first:
        parser.error("--seed begins at the common X test")
    if (args.library or args.restart is not None) and args.ruler is None:
        parser.error("--library and --restart apply only to --ruler")
    if args.library and (args.controls or args.restart is not None):
        parser.error("--library shows the complete unedited run")
    binary = args.bits is not None or args.trace is not None or args.ruler is not None
    iterative = args.loop is not None or args.alternate is not None or binary
    if args.controls is not None and not iterative:
        parser.error("--controls applies only to --loop, --alternate, --trace, --bits or --ruler")
    if args.assignments and args.rate is None:
        parser.error("--set applies only to --rate")
    bypass = args.seed is not None or args.bypass is not None
    if args.ferry is not None or args.scale is not None or iterative or args.rate is not None or bypass:
        if args.edit:
            parser.error("--edit applies only to --choice")
        if bypass and args.redirect is not None:
            parser.error("--redirect applies only to --ferry or --scale")
        if args.rate is not None and args.redirect is not None:
            parser.error("use --set with --rate")
        if iterative and args.redirect is not None:
            parser.error("use --controls with --loop, --alternate, --trace, --bits or --ruler")
        try:
            if args.symbols is not None:
                d = bypass_code(args.symbols, args.m)
                board = bypass_seed(d, args.seed, args.backend)
                print("Magnitude", d)
                for item in bypass_symbols(board, args.m, args.backend):
                    print(item)
                print("Predicted branch ticks", bypass_times(args.symbols, args.seed, args.m))
                raise SystemExit
            if args.seed is not None:
                board = bypass_seed(args.m, args.seed, args.backend)
                result = bypass_seed_replay(board, args.backend)
            elif args.bypass is not None:
                board = ruler_install(args.m, args.bypass, args.y_first, args.backend)
                result = bypass_replay(board, args.backend, flip=args.flip_branch)
            elif args.ruler is not None:
                board = ruler_install(args.m, args.ruler, args.y_first, args.backend)
                if args.library:
                    for entry in ruler_library(board, args.backend):
                        print(entry)
                    raise SystemExit
                result = ruler_replay(board, args.controls or (), args.backend, restart=args.restart)
            elif binary:
                x, y = bits_input(args.trace, args.m) if args.trace is not None else (args.m, args.bits)
                board = bits_install(x, y, args.y_first, args.backend)
                print("Initial counters", (x, y))
                result = bits_replay(board, args.controls or (), args.backend)
            elif args.rate is not None:
                board = rate_install(args.m, args.rate, args.y_first, args.backend)
                result = rate_replay(board, args.assignments or (), args.backend)
            elif args.alternate is not None:
                board = alt_install(args.m, args.alternate, args.y_first, args.backend)
                result = alt_replay(board, args.controls or (), args.backend)
            elif args.loop is not None:
                board = loop_install(args.m, args.loop, args.y_first, args.backend)
                result = loop_replay(board, args.controls or (), args.backend)
            elif args.scale is not None:
                board = scale_install(args.m, args.scale, args.y_first, args.backend)
                result = scale_replay(board, args.redirect, args.backend, flip=args.flip_branch)
            else:
                board = ferry_install(args.m, args.ferry, args.y_first, args.backend)
                result = ferry_replay(board, args.redirect, args.backend)
        except ValueError as e:
            parser.error(str(e))
        for visit in result.visits:
            print(visit)
        print("Detector hits", result.hits)
        raise SystemExit
    if args.redirect is not None:
        parser.error("--redirect applies only to --ferry or --scale")
    if args.choice is not None:
        try:
            board = choice_install(args.m, args.choice, args.y_first, args.backend)
            result = choice_replay(board, args.edit)
        except ValueError as e:
            parser.error(str(e))
        for visit in result.passes:
            print(visit)
        print("Detector hits", result.hits)
        raise SystemExit
    if args.y_first or args.edit:
        parser.error("use a unary program with --y-first, and --choice with --edit")
    if args.m < 0 or ((args.pair or args.carry or args.steer) and args.m > 1):
        parser.error("m must be nonnegative, and at most one with --pair, --carry or --steer")
    simulate = carry_replay if args.carry else pair_replay if args.pair else family_replay
    compare = carry_trial if args.carry else pair_trial if args.pair else family_trial
    if args.steer:
        simulate = steer_replay
    print(" date   A     B     C   tag   debit B  debit C")
    for date, q, tag, b, c in simulate(args.m, args.start, args.commands, args.backend):
        print(f"{date:5} {q.a:3} {q.b:5} {q.c:5} {tag:5} {b:9} {c:8}")
    if args.steer:
        if args.m == 0:
            for down in (0, 1):
                for gate in (0, 1):
                    print(steer_trial(0, 0, gate, args.backend, down=down))
        print(steer_trial(args.m, 1, backend=args.backend))
    else:
        for first in (0, 1):
            for second in ((0,) if args.carry and first else (0, 1)):
                print(compare(args.m, first, second, args.backend))
