"""A direct Flare receiver for a single moving Rule 30 sample.

The chosen command and the western initial strip are external.
The eastern continuation at the appointment is unrestricted.
"""
from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from pathlib import Path
import re

from research.compass_queue.overview.compass_queue import body
from research.compass.tally.compass_tally import Board, calibration
from research.flare.beam.flare_beam import profiles
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import first, sample
from research.penta.visits.penta_visits import table
from research.general.rule30.rule30 import Row, binary

ROOT = REPO_ROOT
KEY = "011011110"


def certificates():
    """Regenerate both ten-cell transition trees from all eastern extensions."""
    proof = (ROOT/"Rule30/FlarePin.lean").read_text()
    reached = {}
    for mode, tick, rest in re.findall(r"\| (true|false), (\d+) => (.*)", proof):
        reached[mode == "true", int(tick)] = set(map(int, re.findall(r"<<< (\d+)", rest)))
    for high, duration in [(False, 8), (True, 16)]:
        cells = {int(KEY[::-1], 2) + (high << 9)}
        for j in range(duration+1):
            p = 83+39*j
            if reached[high, j] != cells:
                raise AssertionError(("certificate mismatch", high, j))
            if j == duration:
                break
            if not bit(p-1) and any(v % 2 != bit(p) for v in cells):
                raise AssertionError(("western disturbance", high, j))
            cells = {step(bit(p-1) + (v << 1) + (extra << 11)) % 1024
                     for v in cells for extra in (0, 1)}
        _, span, patterns = profiles()[int(high)]
        _, q, mask = patterns[6]
        if p % 143 != q or any(not (mask >> (v % (1 << span)) & 1) for v in cells):
            raise AssertionError(("wrong terminal", high))
    return len(reached)


def place(t):
    return 32*t+180+(54-71*t-180) % 143


def prepare(z, t):
    """Only the first t values of the two boundary rays enter the repair."""
    if z < 0 or t < 0:
        raise ValueError("expected nonnegative packed data and tick")
    a = place(t)
    u = z
    v = w = 0
    for j in range(t):
        v |= (u & 1) << j
        w |= ((u >> 1) & 1) << j
        u = step(u)
    size = 31*t+len(KEY)
    west = bytearray(size)
    shifts = tuple(1 << k for k in range(max(0, (t-1).bit_length())))
    mask = (1 << t)-1
    for i in range(size-1, -1, -1):
        level = v | w
        for s in shifts:
            level ^= level >> s
        p = i-size+len(KEY)
        target = bit(83+p) if p < 0 else int(KEY[p])
        if target:
            level ^= mask
        v, w = level, v
        west[i] = 48+((v & 1) if t else target)
    start = a-t-size
    left = "".join(str(bit(38+start-1-i)) for i in range(143))
    return Row(west.decode("ascii")+f"{z:b}"[::-1], start, left)


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    trace: str
    aperture: str
    alarm: int | None
    flipped: int | None
    through: int
    backend: str


def visit(raw, command, retry, program):
    """Run the short-header reader. Only earlier samples determine this opening."""
    if len(binary(raw)) > 2 or command not in range(3) or retry < 0:
        raise ValueError("this replay uses 0..2 raw bits, 0..2 commands and a nonnegative retry")
    q = Board(0, "0"+raw+"0")
    prior = []
    trace = ""
    elapsed = 1+body(raw)
    extent = 3*len(raw)
    for n in range(command+1):
        j = 3*n
        unit = 1 << j
        d = q.distance(j+2)
        ref = calibration(q.header, d, q.P*2*unit+1)
        k = retry if n == command else 0
        t = q.P*(elapsed+unit*((1 if ref else 3)+8*k))+1
        if t > 8193:
            raise ValueError("large appointment, use smaller input or earlier command")
        if n == command:
            return q, t, d, prior, trace
        e = calibration(q.header, d, t)
        t1 = q.P*(elapsed+3*unit)+1
        d1 = q.distance(j+1)
        high = calibration(q.header, d1, t1)
        prior.extend([(t, d, e), (t1, d1, high)])
        trace += "-" if e else str(high)
        if e:
            elapsed += 7*unit
            extent += 3
        else:
            extra = program.rules[n % len(program.rules)] if high else ""
            elapsed += (1 if high else 3)*unit + (body(extra) << extent)
            extent += 3*len(extra)
    raise AssertionError("missing visit")


def run(raw, command, retry=0, *, backend="auto", program=None):
    program = table("3") if program is None else program
    q, t, d, prior, trace = visit(raw, command, retry, program)
    z = int(q.header[::-1], 2) << d
    a = place(t)
    x = prepare(z, t)
    delta = a-t+d
    windows = [(0, delta, len(q.header))]
    windows += [(r, delta+r-dist, 1) for r, dist, _ in prior]+[(t, a-9, 16)]
    name, cells = sample(x, windows, backend)
    if cells[0] != q.header or any(v != str(b) for v, (_, _, b) in zip(cells[1:], prior)):
        raise AssertionError("earlier sample or header changed")
    aperture = cells[-1]
    status = calibration(q.header, d, t)
    if not aperture.startswith(KEY+str(status)):
        raise AssertionError(("receiver", aperture, status))
    states = list(program.states(raw, command))
    expected = "".join(w[0] if w else "-" for _, w in states).ljust(command+1, "-")
    if trace != expected[:-1] or status != int(expected[-1] == "-"):
        raise AssertionError(("raw interpreter", expected, trace, status))
    through = t+2*a-3
    _, normal = first(x, "00", through, name, site=2, vertical=True)
    _, changed = first(x, "00", through, name, site=2, vertical=True, flip=(t, a))
    if (normal, changed) != ((through, None) if status else (None, through)):
        raise AssertionError(("detector", normal, changed))
    return Reading(t, a, expected, aperture, normal, changed, through, name)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--raw", default="0")
    ap.add_argument("--command", type=int, default=1)
    ap.add_argument("--retry", type=int, default=0)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    print("Checked transition sets", certificates())
    print(run(args.raw, args.command, args.retry, backend=args.backend))
