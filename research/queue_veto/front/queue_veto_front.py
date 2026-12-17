"""Replay the source, Duet chain, retained period and short return.

The default check handles one-bit labels without the long native run.
Use --full PATH with the compiled native/queue_veto_front.cpp to add the
17,179,869,184-tick retained periods for the four two-bit labels.
"""
import argparse
from itertools import product
from subprocess import run

from research.queue_veto.cargo.queue_veto_cargo import respond
from research.queue_veto.parity.queue_veto_parity import PROGRAM, pairs, walk
from research.queue_veto.wire.queue_veto_wire import age, body
from research.general.rule30.rule30 import binary


def install(label):
    """Tape, second-generation index, initial age, stage and fixed cut time."""
    label = binary(label) or "0"
    b, w = int(label[0]), label[1:]
    n = len(w)
    tail = "".join(str(1-int(x)) for x in w)+"1"*(n+1)
    cells = "0"*(8*n+6)+pairs(w)+f"{b}1{1-b}0"+pairs(tail)
    m, e = 16*n+16, age(0, cells)
    return cells, m, e, (7 << m)-e-(9*n+10), (15 << m)-e


def source(label):
    """Ordinary CTS commands and cumulative costs. Check one full return."""
    cells, m, e, start, date = install(label)
    label = label or "0"
    b, w = int(label[0]), label[1:]
    n, r = len(w), w.count("1")
    states = list(PROGRAM.states(cells, m+2))
    expected = "0"*r+f"{b}{1-b}"+"0"*(2*n+2-r)
    if len(cells) != 14*n+12 or states[len(cells)] != (0, expected):
        raise AssertionError("first generated tape")
    elapsed = 0
    for i, (phase, tape) in enumerate(states[:-1]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        elapsed += ((1 if high else 3) << i) + (body(emit) << (i+1+len(tape)))
        if elapsed+e != age(i+1, states[i+1][1]):
            raise AssertionError("incorrect command price")
        if i+1 == m:
            active = elapsed
    if label.count("1") % 2:
        if states[m] != (0, "10") or states[m+2] != states[m] or active+e != 13 << m:
            raise AssertionError("failed return")
    elif states[m:] != [(0, "0"), (1, "")] or elapsed >= date or active+e != 7 << m:
        raise AssertionError("wrong drain")
    if not 0 < start < active < date:
        raise AssertionError("stage order")
    return active


def train(label):
    """Rebuild the raw stages by setting one triangular column at a time.

    The west cut is at -64. Tick and moving coordinate suffice to read
    the literal pins. No presumed gate answer is supplied to this layout.
    """
    label = binary(label) or "0"
    b, tail = int(label[0]), label[1:]+"0"
    edge, ready = 16*len(label), 9*len(label)+1
    state = (3-b) << (edge+64)
    for j in range(edge-1, -65, -1):
        if j < 0:
            required, tick = 1, ready-1
        else:
            gate = (edge-j-1)//16
            part = 24652+128*int(tail[gate])
            required, tick = (part >> (j % 16)) & 1, 9*gate
        if ((walk(state, tick) >> (j+64)) & 1) != required:
            state |= 1 << (j+64)
    current = state
    for i, p in enumerate(tail):
        shift = edge-16*(i+1)+64
        if (current >> shift) & 65535 != 24652+128*int(p):
            raise AssertionError("bad gate input")
        current = walk(current, 9)
    pulse = walk(current, 1)
    if pulse % (1 << 64) or (pulse >> 64) & 7 != (1 if label.count("1") % 2 else 4):
        raise AssertionError("bad release")
    return pulse >> 64


def short_period(pulse):
    """Exhaust the full rank-17 period with independent integer arithmetic."""
    start = pulse << 64
    peak = walk(start, 2 << 16)
    end = walk(peak, 2 << 16)
    shift = (peak ^ start).bit_length()-1
    if not 0 <= shift < 64 or (end ^ start) >> shift:
        raise AssertionError("missing tap or bad period")
    return shift-64, peak-start, end-start


def native_period(executable, m, words):
    """Four lanes, including two copies of each when m=16."""
    if (m, len(words)) not in ((16, 2), (32, 4)):
        raise ValueError("wrong batch")
    data = " ".join(map(str, words*(4//len(words))))+"\n"
    result = run([executable, str(m)], input=data, text=True, capture_output=True, check=True)
    rows = [tuple(map(int, row.split())) for row in result.stdout.splitlines()]
    if len(rows) != 4 or rows != rows[:len(words)]*(4//len(words)):
        raise AssertionError("native lane mismatch")
    return rows[:len(words)]


def flight(pulse, ticks, width=360):
    """Advance a closed strip with its origin following the *left* edge."""
    mask = (1 << width)-1
    for _ in range(ticks):
        pulse = ((pulse << 2) ^ (pulse | (pulse << 1))) & mask
    return pulse


def check(strip, flag, backend):
    if strip & 1 != flag:
        raise AssertionError("wrong arrival")
    suffix = f"{strip >> 1:b}"[::-1]
    result = respond(suffix, flag, backend)
    if not flag:
        respond(suffix, flag, backend, veto=True)
    return result


def survey(executable=None, backend="auto"):
    """Test the direct placement and, on one-bit labels, the fixed cut."""
    results = {}
    for length in (1, 2) if executable else (1,):
        labels = ["".join(x) for x in product("01", repeat=length)]
        words = [train(label) for label in labels]
        m = 16*length
        if length == 1:
            rows = [short_period(x) for x in words]
            if executable and native_period(executable, m, words) != rows:
                raise AssertionError("period disagreement")
        else:
            rows = native_period(executable, m, words)
        for label, pulse, (pin, peak, end) in zip(labels, words, rows):
            flag = label.count("1") % 2
            activation = source(label)
            if pin != peak.bit_length()-65 or not -64 <= pin < 0 or end >> (64+pin):
                raise AssertionError("inconsistent retained period")
            actual = peak if flag else 0
            if (actual >> (64+pin)) & 1 != flag:
                raise AssertionError("wrong actual head")
            direct = walk(pulse << (-pin), (1-pin)//2)
            mode, alarm, miss = check(direct, flag, backend)
            if length == 1:
                fixed = flight(pulse, 8 << m)
                if check(fixed, flag, backend) != (mode, alarm, miss):
                    raise AssertionError("placement disagreement")
            results[label] = (pin, peak, end, pulse, activation, alarm, miss, mode)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", metavar="EXECUTABLE")
    for key, row in survey(parser.parse_args().full).items():
        print(key, *row)
