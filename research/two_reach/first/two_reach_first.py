"""Append-only first-HALT verifier and physical dense Rule 30 replay."""

from functools import lru_cache
from typing import NamedTuple

from research.two.barrington import two_barrington as barrington
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two_reach.overview.two_reach import some_true, trim
from research.two_reach.pool.two_reach_pool import clause, prefixes


def batch(labels, pc, h):
    """Prefix hypotheses with no waits and a still-possible terminal HALT."""
    for r in prefixes(labels, pc, h):
        if (r.rows[r.place[0]] & 1) and all(d != "wait" for d, _ in r.path):
            yield tuple(a for a in clause(r, pc) if a != ("one",))


def term(checks):
    return trim(("neg", some_true(("neg", ("atom", a)) for a in checks)))


def pins(labels, pc, h):
    """Unvalued stage, including the high-high identity marker."""
    for checks in batch(labels, pc, h):
        yield from barrington.script(term(checks))
    yield 1
    yield 1


def schedule(labels, pc, horizon):
    """The stage h words are unchanged when the requested horizon grows."""
    if not 0 <= pc < labels or horizon < 0:
        raise ValueError("invalid start or horizon")
    stream, stops = [], []
    for h in range(horizon+1):
        stream.extend(pins(labels, pc, h))
        stops.append(len(stream))
    return tuple(stream), tuple(stops)


def issue(script, table, x, y):
    return tuple(int(read(table, x, y, p[1])) if isinstance(p, tuple) else p for p in script)


def dense(word, state=4):
    """First 57 cells per command of the infinite tape, independent of continuation."""
    word = tuple(word)
    if state not in range(5) or any(b not in (0, 1) for b in word):
        raise ValueError("invalid state or command")
    turns = tuple(q for b in word for q in SLOTS[b])
    initial = fast(turns, 0, 1)[-57*len(word):] if word else ""
    return Row(initial+f"{PACKETS[state]:08b}"[::-1], -len(initial))


class Trace(NamedTuple):
    commands: tuple[int, ...]
    states: tuple[int, ...]
    answers: tuple[bool, ...]


def replay(word, stops, switch=None, backend="auto"):
    """One uninterrupted cone. Switch the second marker cell after sampling it."""
    if (not stops or not 0 < stops[0] or stops[-1] != len(word)
            or any(x >= y for x, y in zip(stops, stops[1:]))):
        raise ValueError("invalid sampling positions")
    if switch is not None and not 0 <= switch < len(stops):
        raise ValueError("invalid polarity switch")
    n = len(word)
    row = dense(word)
    windows = [(39*k, -18*k-1, 9) for k in range(n)]
    windows.append((39*n, -18*n, 8))
    flip = None if switch is None else windows[stops[switch]-1][:2]
    _, raw = sample(row, windows, backend, flip=flip)
    commands = tuple(int(record[0]) for record in raw[:-1])
    states = tuple(PACKETS.index(int(record[-8:][::-1], 2)) for record in raw)
    answers = tuple(record[-3] == "0" for record in (raw[k] for k in stops))
    return Trace(commands, states, answers)


def unit(labels):
    return 13*4**(2*labels+5).bit_length()


@lru_cache(maxsize=128)
def stride(m):
    """Dimension m means m+1 labels, exactly as in First.Global."""
    if m < 0:
        raise ValueError("negative dimension")
    labels = m+1
    choices = 2*labels*labels+2*labels+1
    coefficient = labels*choices**labels*4*unit(labels)
    return 2**labels*(coefficient+1)


def release(m, h):
    if h < 0:
        raise ValueError("negative horizon")
    return (h+1)*stride(m)


def global_script(t, cycle=0):
    """All dimensions at zero-based global stage t, without delimiter pins."""
    if t < 0:
        raise ValueError("negative stage")
    n = 0
    while stride(n) <= t+1:
        index, residue = divmod(t+1, stride(n))
        if residue == 0:
            for q in range(n+1):
                entry = "atom", ("entry", n, q)
                for checks in batch(n+1, q, index-1):
                    lifted = term(("input", n, a) for a in checks)
                    yield from barrington.script(("both", entry, lifted), cycle=cycle)
        n += 1


def global_pins(t):
    """The default cycle followed by two high delimiter pins."""
    yield from global_script(t)
    yield 1
    yield 1


def global_issue(script, table, pc, x, y):
    def value(a):
        if a[1]+1 != len(table):
            return False
        return pc == a[2] if a[0] == "entry" else read(table, x, y, a[2])
    return tuple(int(value(p[1])) if isinstance(p, tuple) else p for p in script)
