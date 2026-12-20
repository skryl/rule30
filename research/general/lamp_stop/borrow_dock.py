"""A stationary all-time detector after a finite serial program."""

from functools import lru_cache

from research.general.grid_revisit.grid_revisit_phase_alarm import Dock, chain
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.turn.hidden_tile_turn import MARKER

SITE = -194


def port(d):
    return Dock(d, 0).port


def date(d):
    return Dock(d, 0).date


def limit(d):
    """Every initial site i below this even cutoff equals int(i % 2 == 0)."""
    return -202-4*(date(d)-1)


def origin(d):
    return port(d)+d-1


@lru_cache(maxsize=3)
def terminal(d):
    """The exact row strictly below port(d), in increasing site order."""
    s = chain(Dock(d, 0))
    start = port(d)-len(s)
    if start != limit(d)+4*d:
        raise AssertionError("terminal extent")
    return Row(s, start, "01")


@lru_cache(maxsize=6)
def post(d, n):
    """First n Landing.post digits, each 2*left+right, including the adapter."""
    if n < 0 or d < 0:
        raise ValueError("negative deadline or length")
    if not n:
        return ()
    row = terminal(d)
    first = 2*(1-row[port(d)-1])+1
    if n == 1:
        return first,
    if EXE.is_file() and n >= 1024:
        probes = [(i, port(d)-3-i, 2) for i in range(n-1)]
        _, cells = sample(row, probes)
        return (first, *(int(bits, 2) for bits in cells))
    width = 2*(n-1)
    data = row.data[:-1]
    packed = int(("10"*((width+1)//2)+data)[-width:], 2)
    digits = [first]
    for _ in range(n-1):
        digits.append(packed & 3)
        packed = (packed >> 2) ^ (packed | (packed >> 1))
    return tuple(digits)


def assemble(d, core, *, right="0"):
    """Restore the remaining west from just the first 2*d operand cells.

    core is the initial physical row from site origin(d)-2*d eastward,
    including any state sites. This finite cone determines every pair on
    the opposite diagonal up to tick d. The native inverse recovers all
    remaining western sites from their required receiver values.
    """
    from research.hidden_tile.restart.hidden_tile_restart import _inverse
    if d < 1 or len(core) < 2*d:
        raise ValueError("expected positive d and at least 2*d physical sites")
    _, trace = sample(Row(core[:2*d]), [(t, t, 2) for t in range(d)])
    boundary = "".join(str(int(pair[::-1], 2)) for pair in trace)
    west = _inverse(terminal(d).data[:-1], d, boundary)
    if limit(d)+len(west) != origin(d)-2*d:
        raise AssertionError("unexpected contact geometry")
    return Row(west+core, limit(d), "01", right)


def install(jobs, g=1, *, right="0"):
    from research.general.lamp_stop.borrow import fit
    from research.general.lamp_stop.borrow_script import code
    v = code(jobs)
    d = len(v)+1
    operand = fit(v+(f"{post(d, 1)[0]:02b}",))
    return assemble(d, operand+f"0{int(bool(g))}", right=right)


def delayed(jobs, g, k):
    """Activate from a remote request. A full receiver is large for this route."""
    from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_route import (
        date as contact, stream,
    )
    from research.general.lamp_stop.borrow_script import code
    v = code(jobs)
    d = contact(k)+len(v)+1
    script = v+post(d, 1)
    core = stream(origin(d), k, script, g)
    return assemble(d, core.data, right=core.right)


def replay(jobs, g=1, *, delay=None, flip_control=None, flip_literal=None, scan=True,
           backend="auto"):
    """Return the engine, starting tick, state bits, and exact match dates.

    Optional zero-based edits happen just after a job's entry state was read.
    A scan checks all ticks through one beyond the report date.
    """
    from research.general.lamp_stop.borrow_script import Op
    jobs = tuple(jobs)
    if delay is None:
        start = 0
        row = install(jobs, g)
    else:
        from research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_route import (
            date as contact,
        )
        start = contact(delay)
        row = delayed(jobs, g, delay)
    t = start
    d = start+sum(job.ticks() for job in jobs)+1
    j = origin(d)
    reads, edits = [], []
    for i, job in enumerate(jobs):
        reads.append((t, j+1-t, 1))
        if i == flip_control:
            edits.append((t, j+1-t))
        if i == flip_literal:
            if not isinstance(job, Op) or job.mask() != 4:
                raise ValueError("literal edit requires a single-site Boolean opcode")
            edits.append((t, j-3-t))
        t += job.ticks()
    if len(edits) != sum(index is not None for index in (flip_control, flip_literal)):
        raise ValueError("edit index out of range")
    reads.append((d-1, port(d)+1, 1))
    ticks = range(0 if scan else date(d)-1, date(d)+2)
    alarms = [(t, SITE, len(MARKER)) for t in ticks]
    engine, values = sample(row, sorted(reads+alarms), backend, flips=edits)
    states, found = [], []
    for (t, _, width), word in zip(sorted(reads+alarms), values):
        if width == 1:
            states.append(int(word))
        elif word == MARKER:
            found.append(t)
    return engine, start, tuple(states), tuple(found)


if __name__ == "__main__":
    from argparse import ArgumentParser
    from research.general.lamp_stop.borrow_script import parse
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("jobs", nargs="*", type=parse, help="little-endian word or opcode:literal")
    parser.add_argument("--g", type=int, choices=(0, 1), default=1)
    parser.add_argument("--delay", type=int, help="use a large, remotely launched installation")
    parser.add_argument("--near", action="store_true", help="sample just three ticks at report")
    parser.add_argument("--flip-control", type=int)
    parser.add_argument("--flip-literal", type=int)
    args = parser.parse_args()
    engine, t, states, times = replay(
        args.jobs, args.g, delay=args.delay, scan=not args.near, flip_control=args.flip_control,
        flip_literal=args.flip_literal,
    )
    print("engine", engine, "start", t, "states", *states)
    print("fixed detector", SITE, "hits", *times)
