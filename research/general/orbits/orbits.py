"""Sample many windows on a single exact Rule 30 light cone."""
from research import REPO_ROOT
from pathlib import Path
from subprocess import run

EXE = REPO_ROOT.joinpath("orbit_fast")


def cone(row, lo, stop):
    """Pack the initial interval [lo,stop), extending both periodic tails."""
    a, b = row.start, row.start+len(row.data)
    def repeat(s, start, length):
        if length <= 0:
            return ""
        i = start % len(s)
        return (s*((i+length+len(s)-1)//len(s)))[i:i+length]
    return (repeat(row.left[::-1], lo-a, min(a, stop)-lo) +
            row.data[max(0, lo-a):max(0, stop-a)] +
            repeat(row.right, max(0, lo-b), stop-max(lo, b)))


def _changes(flip, flips, end):
    result = []
    for change in [*flips] + ([] if flip is None else [flip]):
        if len(change) != 2 or change[0] < 0:
            raise ValueError("expected a nonnegative tick and a site for each flip")
        if change[0] < end:
            result.append(tuple(change))
    return result


def sample(row, windows, backend="auto", *, flip=None, flips=()):
    """Return (backend, raw strings) for (tick, site, width) windows.

    Optional flip=(tick, physical site) and flips=[...] apply after sampling
    the specified tick. Repeated changes to one site on one tick toggle it
    once each, so pairs cancel.
    """
    windows = list(windows)
    if not windows or any(t < 0 or w < 1 for t, _, w in windows):
        raise ValueError("supply nonempty windows with positive widths at nonnegative ticks")
    if any(a[0] > b[0] for a, b in zip(windows, windows[1:])):
        raise ValueError("times must be nondecreasing")
    changes = _changes(flip, flips, windows[-1][0])
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from research.general.channel.channel import observe
        return "python", list(observe(row, windows, flips=changes))
    left = min(j-t for t, j, _ in windows)
    right = max(j+t+w for t, j, w in windows)
    args = [EXE, backend]
    for tick, site in changes:
        left = min(left, site-tick)
        right = max(right, site+tick+1)
    for tick, site in changes:
        args.extend(("--flip", str(tick), str(site-tick-left)))
    text = cone(row, left, right)+"\n"
    text += "".join(f"{t} {j-left-t} {w}\n" for t, j, w in windows)
    result = run(args, input=text, capture_output=True, text=True, check=True)
    name, *samples = result.stdout.splitlines()
    if [len(s) for s in samples] != [w for _, _, w in windows]:
        raise RuntimeError("incomplete output from orbit_fast")
    return name, samples


def suffix(row, windows, backend="auto"):
    """Exact physical samples with an all-zero eastern tail and no interventions.

    In the frame moving east at unit speed the update at i uses only
    i, i+1, i+2. Consequently no initial site west of the leftmost
    requested ray can matter, and no new bit appears east of the last high.
    """
    windows = list(windows)
    if "1" in row.right:
        raise ValueError("suffix sampling requires an all-zero eastern tail")
    if not windows or any(t < 0 or t >= 2**63 or w < 1 for t, _, w in windows):
        raise ValueError("expected nonnegative ticks below 2**63 and positive widths")
    if any(a[0] > b[0] for a, b in zip(windows, windows[1:])):
        raise ValueError("times must be nondecreasing")
    left = min(j-t for t, j, _ in windows)
    right = max(row.start+len(row.data), max(j-t+w for t, j, w in windows))
    initial = cone(row, left, right)
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        x, prev = int(initial[::-1], 2), 0
        samples = []
        for t, j, w in windows:
            for _ in range(t-prev):
                x ^= (x >> 1) | (x >> 2)
            prev = t
            bits = (x >> (j-t-left)) & ((1 << w)-1)
            samples.append(format(bits, f"0{w}b")[::-1])
        return "python", samples
    text = initial+"\n"+"".join(f"{t} {j-t-left} {w}\n" for t, j, w in windows)
    out = run([EXE, backend, "--suffix"], input=text, capture_output=True, text=True, check=True)
    name, *samples = out.stdout.splitlines()
    if [len(s) for s in samples] != [w for _, _, w in windows]:
        raise RuntimeError("incomplete suffix output from orbit_fast")
    return name, samples


def rewind(commands, terminal, width, backend="auto", *, drive_east=False):
    """Bit-parallel temporal columns, from site zero to the west.

    Low bits are early. The top bit in each column comes from the
    required last row. By default site one is fixed low. With drive_east,
    positive sites start blank and evolve under the prescribed site zero.
    """
    if width < 0 or not terminal or set(terminal) - {"0", "1"} or set(commands) - {"0", "1"}:
        raise ValueError("expected binary drive, nonempty terminal and nonnegative width")
    if backend != "python" and (backend != "auto" or EXE.is_file()):
        mode = "--west-driven" if drive_east else "--west"
        proc = run([EXE, backend, mode, str(width)], input=commands+"\n"+terminal+"\n",
                   text=True, capture_output=True, check=True)
        name, result = proc.stdout.splitlines()
        if len(result) != width or (backend != "auto" and name != backend):
            raise RuntimeError("incomplete inverse strip from orbit_fast")
        return result
    ticks = len(commands)
    high = 1 << ticks
    mask = high-1
    a, b = int(commands[::-1] or "0", 2), 0
    if drive_east:
        state = 0
        for t, bit in enumerate(commands):
            b |= (state & 1) << t
            state = ((state << 1) | int(bit)) ^ (state | (state >> 1))
    cells = bytearray(width)
    for j in range(width):
        if terminal[j % len(terminal)] == "1":
            a |= high
        cells[width-j-1] = 48+(a & 1)
        a, b = ((a >> 1) ^ (a | b)) & mask, a
    return cells.decode("ascii")


def rewind_moving(west, east, terminal, width, backend="auto"):
    """Recover sites -width through -1 from histories at -1-t and -t.

    Histories run from tick 0 through T-1. The terminal row gives the
    left-moving addresses 0, -1, -2, ... at tick T, repeated as needed.
    Requires the native runner.
    """
    if (width < 0 or not terminal or len(west) != len(east) or
            any(set(s) - {"0", "1"} for s in (west, east, terminal))):
        raise ValueError("expected two equal binary histories, a terminal row and a width")
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for moving inverse strips")
    proc = run([EXE, backend, "--west-moving", str(width)],
               input=west+"\n"+east+"\n"+terminal+"\n",
               text=True, capture_output=True, check=True)
    name, result = proc.stdout.splitlines()
    if len(result) != width or (backend != "auto" and name != backend):
        raise RuntimeError("incomplete moving inverse strip from orbit_fast")
    return result


def first(row, word, through, backend="auto", *, site=0, flip=None, flips=(), vertical=False):
    """Check a stationary detector every tick from 0 through the given time.

    With vertical=True, match consecutive readings of one cell, oldest
    first, and return the tick of the final bit. The default reads a
    simultaneous spatial word beginning at site.
    The initial cone fixes the stopping tick. Diagnostic changes via
    flip=(tick, site) or flips=[...] are applied after checking that
    tick. An absent match in this finite interval is returned as None.
    """
    if not 1 <= len(word) <= 64 or set(word) - {"0", "1"} or through < 0:
        raise ValueError("expected one to 64 bits and a nonnegative horizon")
    span = 1 if vertical else len(word)
    left = site-through
    changes = [(t, x) for t, x in _changes(flip, flips, through)
               if left <= x-t and x+t < site+span+through]
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from research.general.channel.channel import observe
        windows = [(t, site, span) for t in range(through+1)]
        history = ""
        for i, v in enumerate(observe(row, windows, flips=changes)):
            history = (history+v)[-len(word):] if vertical else v
            if history == word:
                return "python", i
        return "python", None
    bits = cone(row, left, site+span+through)
    args = [EXE, backend, "--column" if vertical else "--first", word]
    for tick, x in changes:
        args.extend(("--flip", str(tick), str(x-tick-left)))
    proc = run(args, input=bits+"\n", text=True, capture_output=True, check=True)
    name, output = proc.stdout.splitlines()
    t = int(output)
    if t < -1 or t > through or (vertical and 0 <= t < len(word)-1):
        raise RuntimeError("invalid first hit from orbit_fast")
    return name, None if t == -1 else t


def ports(row, word, through, count, backend="auto", *, site=0, flip=None, flips=()):
    """Watch one word at consecutive starts site through site+count-1.

    Return (engine, (tick, start)) at the earliest match, breaking ties by
    the leftmost absolute start. No match through the horizon yields None
    instead of a pair. As in sample(), edits follow observation at a tick.
    """
    if not word or set(word) - {"0", "1"} or through < 0 or count < 1:
        raise ValueError("expected a binary word, positive count and nonnegative horizon")
    span = len(word)+count-1
    left, stop = site-through, site+span+through
    changes = [(t, x) for t, x in _changes(flip, flips, through)
               if left <= x-t and x+t < stop]
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from research.general.channel.channel import observe
        windows = [(t, site, span) for t in range(through+1)]
        for t, frame in enumerate(observe(row, windows, flips=changes)):
            offset = frame.find(word)
            if offset >= 0:
                return "python", (t, site+offset)
        return "python", None
    args = [EXE, backend, "--ports", str(count), word]
    for tick, x in changes:
        args.extend(("--flip", str(tick), str(x-tick-left)))
    proc = run(args, input=cone(row, left, stop)+"\n", text=True, capture_output=True, check=True)
    name, output = proc.stdout.splitlines()
    tick, offset = map(int, output.split())
    if (tick, offset) == (-1, -1):
        return name, None
    if not (0 <= tick <= through and 0 <= offset < count):
        raise RuntimeError("invalid first port match from orbit_fast")
    return name, (tick, site+offset)


def rays(row, word, through, backend="auto", *, site=0, flip=None, flips=()):
    """List every tick with word beginning at site+t, inclusive of both endpoints.

    The word is in increasing physical site order. A diagnostic edit is
    applied after any match at its tick, just as in sample().
    """
    if not 1 <= len(word) <= 64 or set(word) - {"0", "1"} or through < 0:
        raise ValueError("expected one to 64 bits and a nonnegative horizon")
    stop = site+len(word)+2*through
    changes = [(t, x) for t, x in _changes(flip, flips, through)
               if site <= x-t and x+t < stop]
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from research.general.channel.channel import observe
        windows = ((t, site+t, len(word)) for t in range(through+1))
        trace = observe(row, windows, flips=changes)
        return "python", [t for t, bits in enumerate(trace) if bits == word]
    args = [EXE, backend, "--rays", word]
    for tick, x in changes:
        args.extend(("--flip", str(tick), str(x-tick-site)))
    proc = run(args, input=cone(row, site, stop)+"\n", text=True, capture_output=True, check=True)
    name, *output = proc.stdout.splitlines()
    times = list(map(int, output))
    if times and (times[0] < 0 or times[-1] > through or
                  any(t >= u for t, u in zip(times, times[1:]))):
        raise RuntimeError("invalid ray matches from orbit_fast")
    return name, times
