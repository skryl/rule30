"""Online two-cell timing for the unmounted five-rule example.

The timer uses rank, strobe count, installed tap coordinates and rule
lengths. No candidate tape is supplied to step(). The initial appointment
is selected separately for each input, as in GuardTimer.run.
"""

from dataclasses import dataclass

from research.compass.tally.compass_tally import evolve
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, words

PERIOD = 8
WIDTH = 128
SHAPE = (0, 5, 0, 0, 0)
TAP_COUNT = 16
PROGRAM = Program(("", "00001", "", "", ""))


def multiplier(k, n, b):
    z = n-((3+2*b) << k)
    if z < (4 << k):
        return None
    return 1 << (z.bit_length()-1), (z >> (k+2)) & 1


def duration(k, n, b, second, emit):
    scale = multiplier(k, n, b)
    if scale is None:
        return None
    power, low = scale
    body = (age(0, emit)-5)//2
    return ((1 if b else 3) << k)+power*body+((second ^ low) << (k+2))


@dataclass(frozen=True)
class Reading:
    rank: int
    strobe: int
    head: int
    probe: int | None
    bit: int | None
    wait: int | None


def step(k, n, read, taps):
    """The command receives only two samples and the five-cell header."""
    current = read(n)
    b = current >> taps[k+1] & 1
    if multiplier(k, n, b) is None:
        return Reading(k, n, b, None, None, None)
    probe = n+((1 if b else 3) << k)
    bit = read(probe) >> taps[k+2] & 1
    header = f"{current >> (WIDTH-5):05b}"[::-1]
    phase = k % len(SHAPE)
    offset = sum(SHAPE[:phase])
    emit = header[offset:offset+SHAPE[phase]] if b else ""
    return Reading(k, n, b, probe, bit, duration(k, n, b, bit, emit))


def schedule(start, count, read, taps):
    report = []
    n = start
    for k in range(count):
        entry = step(k, n, read, taps)
        report.append(entry)
        if entry.wait is None:
            break
        if not n < entry.probe <= n+entry.wait:
            raise AssertionError("noncausal sample")
        n += entry.wait
    return tuple(report)


def exhaustive():
    """Finite arithmetic check over arbitrary admissible offset values."""
    count = 0
    for k in range(10):
        for w in words(8):
            for d in (0, 1 << k, 2 << k, (4 << k)-2):
                n = d+age(k, w)
                s = multiplier(k, n, int(w[:1] or "1"))
                expected = None if not w else (1 << (k+1+len(w)), int(w[1:2] or "1"))
                if s != expected:
                    raise AssertionError("wrong scale or parity")
                count += 1
    return count


def direct(*, native=False):
    """Compare timer appointments with a bit-parallel ordinary evolution."""
    rows = [1 << (WIDTH-1)]
    for _ in range(1 << TAP_COUNT):
        rows.append(evolve(rows[-1], PERIOD))
    taps = [(rows[0] ^ rows[1 << k]).bit_length()-1 for k in range(TAP_COUNT)]
    if min(taps) < 0 or taps != sorted(set(taps), reverse=True):
        raise AssertionError("invalid tap ordering")
    selected = {0, *(1 << k for k in range(TAP_COUNT))}

    def read(n):
        selected.add(n)
        return rows[n]

    def flipped(n, tap):
        def modified(u):
            return read(u) if u < n else evolve(rows[n] ^ (1 << tap), (u-n)*PERIOD)
        return modified

    first_bias = 0 if read(1) >> taps[1] & 1 else 2
    records = []
    edits = 0
    for w in ("1"+"0"*11, "0"*12, "01", ""):
        start = first_bias+age(0, w)
        count = 12 if w == "01" else 13
        run = schedule(start, count, read, taps)
        reference = list(PROGRAM.states(w, count-1))
        if len(run) != len(reference):
            raise AssertionError("premature stop")
        for a, (_, tape) in zip(run, reference):
            if a.head != int(tape[:1] or "1") or bool(tape) != (a.wait is not None):
                raise AssertionError("source mismatch")
            if a.wait is None:
                continue
            k, n = a.rank, a.strobe
            change = step(k, n, flipped(n, taps[k+1]), taps)
            if a.wait == change.wait:
                raise AssertionError("head diagnostic did not change command")
            alter = step(k, n, flipped(a.probe, taps[k+2]), taps)
            if abs(a.wait-alter.wait) != 4 << k:
                raise AssertionError("wrong pop diagnostic")
            edits += 2
        records.append(run)
    name = "integer"
    if native:
        if not EXE.is_file():
            raise RuntimeError("build orbit_fast for the native replay")
        ticks = sorted(selected)
        name, data = sample(Row("1"), [(PERIOD*t, PERIOD*t-WIDTH+1, WIDTH) for t in ticks])
        if any(rows[t] != int(s[::-1], 2) for t, s in zip(ticks, data)):
            raise AssertionError("native light-cone mismatch")
        # The runner flips *after* sampling its chosen tick. At the next
        # probe this is the ordinary forward evolution of the flipped row.
        entry = records[2][1]
        t, u = PERIOD*entry.strobe, PERIOD*entry.probe
        tap = taps[entry.rank+1]
        _, after = sample(Row("1"), [(u, u-WIDTH+1, WIDTH)], flip=(t, t-WIDTH+1+tap))
        if int(after[0][::-1], 2) != flipped(entry.strobe, tap)(entry.probe):
            raise AssertionError("native intervention mismatch")
    return name, len(selected), edits, tuple(records)


if __name__ == "__main__":
    print("scale and parity cases", exhaustive())
    name, count, changes, records = direct(native=EXE.is_file())
    print(name, "windows", count, "edited commands", changes)
    for run in records:
        print("".join(str(a.head) for a in run), [a.strobe for a in run])
