"""A moving Bobbin queue and a delayed stationary comparison.

The unshortened plan uses a full moving-clock multiple, permitting
all-backward synthesis. The finite replay uses a much shorter delay.
"""
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper.loom.copper_loom import base, field, measure, source, stream
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.general.orbits.orbits import first, sample
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Row


HEADER = "".join(TABLE)
WALL = "".join(bit(46-i) for i in range(143))


@dataclass(frozen=True)
class Plan:
    tape: str
    period: int
    delay: int
    left: int
    right: int
    cut: int


def plan(word, short=False):
    """Select placements without an equality test, a queue run or rank search."""
    tape = load(word)
    size = len(tape)
    radius = (len(HEADER) + size + 1)//2
    period = 1 << (radius.bit_length() + radius)
    delay = 143 if short else 143 * (period << (2*size - 3 if size >= 2 else 0))
    origin = 19 if short else 1 + delay + (period << (10*size + 3))
    a, b = measure(word)
    return Plan(tape, period, delay, origin+a//10, origin+b//10,
                base(origin+max(0, len(word)-9)//60)+43)


def age(k, tape):
    return (2*((1 << len(tape))-1+int(tape[::-1] or "0", 2))+5) << k


def verify_dates(word):
    """Independent command-by-command source check through the contact."""
    p = plan(word)
    w = len(p.tape)
    tape, written = p.tape, 0
    command = w+6
    for j in range(command):
        if tape[0] == "1":
            written += 1
            tape += TABLE[j % 5]
        tape = tape[1:]
    if written != len(word)+1 or not tape.startswith("1") or TABLE[command % 5] != X:
        raise AssertionError("missing generated write")
    start = age(0, p.tape)
    a = p.period*(age(command, tape)-start)
    b = p.period*(age(command+1, tape[1:]+X)-start)
    if not a < p.delay < p.delay+10 < b:
        raise AssertionError("missed active interval")
    if not base(max(p.left, p.right))+43 <= p.cut <= base(min(p.left, p.right))+command+1:
        raise AssertionError("decision outside parsed band")
    exhausted = source(word)
    if exhausted is not None:
        t = p.period*(age(exhausted, "")-start)
        if not t < p.delay + 50 + 572*min(p.left, p.right):
            raise AssertionError("premature alarm")
    return command, written, exhausted


def short_row(word):
    """Real literal suffix and a 143-tick delay, outside full source timing."""
    p = plan(word, short=True)
    masks = field(p.left, p.right)
    suffix = HEADER+p.tape
    drive = []
    x = int(suffix[::-1], 2)
    for _ in range(p.delay):
        drive.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    # Rewind a full extra western period to check the seam.
    target = "".join(str(masks[z]) for z in range(9-143+p.delay, p.cut))
    data = backward(target, drive)
    if data[:143] != WALL[::-1] or len(data)-143 != p.cut-p.delay-9:
        raise AssertionError("bad exterior")
    return p, Row(data[143:]+suffix, 9, WALL, "0")


def replay(i, j, backend="auto"):
    word = stream(i, j)
    bounds = verify_dates(word)
    p, row = short_row(word)
    slot = min(p.left, p.right)
    decision = p.delay+10, base(slot)+10
    end = p.delay+50+572*slot
    mode, (actual, signal) = sample(row, [(p.delay, 0, p.cut), (*decision, 1)], backend)
    masks = field(p.left, p.right)
    if actual != "".join(str(masks[z]) for z in range(p.cut)):
        raise AssertionError("bad mask installation")
    if int(signal) != (bounds[-1] is not None):
        raise AssertionError("bad decision cell")
    hits = []
    for edit in (None, decision):
        _, event = first(row, "00", end+20, backend, site=2, flip=edit, vertical=True)
        if event != (end if bool(int(signal)) ^ bool(edit) else None):
            raise AssertionError(("detector", end, event))
        hits.append(event)
    return mode, bounds, tuple(hits)


if __name__ == "__main__":
    for operands in ((0, 0), (1, 0), (0, 1), (1, 1)):
        print(*operands, *replay(*operands))
