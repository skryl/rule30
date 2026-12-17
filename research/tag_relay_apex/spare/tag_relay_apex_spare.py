"""Verify physical recovery after a skipped, blanked, nicked and intact flag."""

from dataclasses import dataclass, field
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import AT, SITE as OUTPUT
from research.hidden_tile.holly_apex_retry.hidden_tile_holly_apex_retry import APPEND, VALUES, fields, update
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile
from research.tag_relay_apex.bridge_fault.tag_relay_apex_bridge_fault import L, PROBES, SITE, WINDOW as PRIMARY_WINDOW
from research.tag_relay_apex.launch.tag_relay_apex_launch import pulse
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import test
from research.tag_relay_apex.rescue.tag_relay_apex_rescue import classify
from research.tag_relay_apex.solo.tag_relay_apex_solo import classify as solo, offsets

WINDOW = max(PRIMARY_WINDOW, offsets(PROBES)[-1]+1)

# The final D pop and four I pops. Include the next cursor for compilation.
PATH = (("D", 12), *(("I", j) for j in range(5)))


def spare(op, t):
    """A vacant label for each cursor, independent of the queue."""
    if op not in APPEND or t not in range(13):
        raise ValueError("expected D/H/I and cursor in 0..12")
    if not t:
        return 12
    if op == "I":
        return 14 if t == 1 else 13-t
    return (24-t) % 13


def swap(op, t, v):
    q = spare(op, t)
    return q if v == 6 else 6 if v == q else v


def command(op, t, following, permit):
    """Compile a relabelled step. Both incoming flag codes obey one rule."""
    def dest(i):
        v = swap(op, t, VALUES[5 if i == 6 else i])
        w = update(op, t, v, permit=permit)
        return VALUES.index(swap(*following, w))
    return tuple(map(dest, range(16)))


@lru_cache(maxsize=1)
def west(backend):
    """The same program and enabled gates for both test inputs."""
    y = ""
    for k in reversed(range(len(PATH)-1)):
        code = compile(command(*PATH[k], PATH[k+1], True))
        x = board(code, 0, y, backend=backend)
        y = x.data[:-WIDTHS[0]]
    return y


@dataclass(frozen=True)
class Replay:
    engine: str
    phases: tuple
    words: tuple
    nicked: tuple
    intact: tuple
    reports: tuple
    primary: str = field(repr=False)
    secondary: str = field(repr=False)


def replay(value=0, *, backend="auto"):
    """Sample both columns from the very same evolving Rule 30 row.

    The native sampler reads windows before simultaneous flips. Each edit is
    confirmed to act on a genuine high. Clearing already low cells is a no-op.
    """
    if value not in (0, 4):
        raise ValueError("fixture expects the last D pop at value 0 or 4")
    labels = (0, 13, 15, 15, 15) if value == 0 else (4, 3, 2, 1, 0)
    phases = tuple(VALUES.index(swap(*PATH[k], v)) for k, v in enumerate(labels))
    y = west(backend)
    p = phases[0]
    row = Row(y+word(PHASES[p], WIDTHS[p]), -len(y), right="1010")
    end = (len(phases)-1)*L+WINDOW
    changes = [(AT, OUTPUT)]
    checks = {(AT, OUTPUT): "1"}
    words = []
    for k, i in enumerate(phases):
        base = k*L
        pack = pulse(i)
        if swap(*PATH[k], fields(pack)[0]) != labels[k]:
            raise AssertionError(("register", k))
        checks[base, 0] = word(PHASES[i], WIDTHS[i])
        checks[base+662, -645] = pack
        checks[base+2066, -877] = "0110" if i == 5 else "0000"
        n = (2 if k == 2 else 1 if k == 3 else 0) if i == 5 else 0
        changes.extend((base+2066, -876+j) for j in range(n))
        words.append(("0110", "0010", "0000")[n] if i == 5 else "0000")
    windows = [(t, SITE, 14) for t in range(end)]
    windows.extend((t, j, len(s)) for (t, j), s in checks.items())
    windows.sort()
    engine, samples = sample(row, windows, backend, flips=changes)
    for (t, j, _), s in zip(windows, samples, strict=True):
        if j != SITE and checks[t, j] != s:
            raise AssertionError(("physical", t, j, checks[t, j], s))
    primary = "".join(s[0] for (_, j, _), s in zip(windows, samples) if j == SITE)
    secondary = "".join(s[-1] for (_, j, _), s in zip(windows, samples) if j == SITE)
    if (len(primary), len(secondary)) != (end, end):
        raise AssertionError("incomplete sensor data")
    nicked = (3*L+2104,) if not value else ()
    intact = (4*L+2109,) if not value else ()
    for dense in (False, True):
        if test(primary, PROBES, True, dense=dense) != nicked:
            raise AssertionError("unexpected nicked match")
        if test(primary, PROBES, False, dense=dense) != intact:
            raise AssertionError("unexpected intact match")
    reports = classify(primary, secondary, PROBES)
    expected = () if value else ((2*L, "blank"), (3*L, "nick"), (4*L, "pass"))
    if reports != expected:
        raise AssertionError(("rescue", reports, expected))
    if solo(secondary, PROBES) != reports:
        raise AssertionError("one-site and two-site diagnoses disagree")
    return Replay(engine, phases, tuple(words), nicked, intact, reports, primary, secondary)


if __name__ == "__main__":
    for v in (0, 4):
        trace = replay(v)
        print(trace, len(trace.primary), "ticks", flush=True)
