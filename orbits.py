"""Sample many windows on a single exact Rule 30 light cone."""
from pathlib import Path
from subprocess import run

EXE = Path(__file__).with_name("orbit_fast")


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
        from channel import observe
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


def first(row, word, through, backend="auto", *, site=0, flip=None, flips=()):
    """Check a stationary detector every tick from 0 through the given time.

    The initial cone fixes the stopping tick. Diagnostic changes via
    flip=(tick, site) or flips=[...] are applied after checking that
    tick. An absent match in this finite interval is returned as None.
    """
    if not 1 <= len(word) <= 64 or set(word) - {"0", "1"} or through < 0:
        raise ValueError("expected one to 64 bits and a nonnegative horizon")
    left = site-through
    changes = [(t, x) for t, x in _changes(flip, flips, through)
               if left <= x-t and x+t < site+len(word)+through]
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from channel import observe
        windows = [(t, site, len(word)) for t in range(through+1)]
        return "python", next((i for i, v in enumerate(observe(row, windows, flips=changes))
                               if v == word), None)
    bits = cone(row, left, site+len(word)+through)
    args = [EXE, backend, "--first", word]
    for tick, x in changes:
        args.extend(("--flip", str(tick), str(x-tick-left)))
    proc = run(args, input=bits+"\n", text=True, capture_output=True, check=True)
    name, output = proc.stdout.splitlines()
    t = int(output)
    if t < -1 or t > through:
        raise RuntimeError("invalid first hit from orbit_fast")
    return name, None if t == -1 else t
