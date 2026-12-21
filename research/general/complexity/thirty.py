"""Reconstruct the 59 transitions of the thirty-state scanner.

Use whole rows of bits for the independent local check. The program driver
then works at instruction boundaries. A single full physical layer already
takes 207,832,320 ticks, so this is not a full-grid replay.
"""

from functools import cache
import re

from research import REPO_ROOT
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_scan as scan
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_wave import cells
from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow
from research.general.complexity.sweep import Branch, ON, PAD, DEBIT


DEVICE = scan.MEDIUM
N = 30
CAP = max(DEVICE.positions) + DEVICE.shift
LENGTH = 2*CAP + 1
TICKS = (DEVICE.ticks + LENGTH*flow.TICKS)*N
WIDTH = (DEVICE.width + LENGTH*flow.WIDTH)*N


def pack(word):
    """The earliest symbol lives at the least significant end."""
    return int("".join(("00", "01", "11")[int(c)] for c in reversed(word)), 2)


def image(raw, width, word):
    """Return all reliable outgoing trits without specifying the next input."""
    out = []
    mask = (1 << width)-1
    for c in word:
        out.append(str(scan.prime._end(raw, width)))
        raw = scan.prime._tick(raw, mask, int(c))
    while width >= 2:
        out.append(str(scan.prime._end(raw, width)))
        trim = 1 if raw & 1 else 2
        raw = scan.prime._tick(raw, mask, 0) >> trim
        mask >>= trim
        width -= trim
    return "".join(out)


@cache
def entries():
    """Recover each intermediate pulse count and label without the Lean table."""
    raw, width, prefix = scan.combined(DEVICE)
    marker = scan._input(DEVICE)
    rows = []
    for i, pos in enumerate(DEVICE.positions):
        out = image(raw, width, scan.Q*pos+marker)
        count, bit = DEVICE.expected(i)
        matches = []
        for port in range(4):
            extra, hot = scan._correct(DEVICE, port+1)
            held = count-extra
            label = scan.prime.PATTERNS[port+1]
            if held >= 0 and hot == bit and out.startswith(prefix+scan.Q*held+label):
                matches.append((pos, held, port))
        if len(matches) != 1:
            raise ValueError(("expected a unique physical response", i, matches))
        rows.append(matches[0])
    return tuple(rows)


def verify():
    """Compare the rebuilt raw fields and all slot certificates with Lean."""
    src = (REPO_ROOT / "Rule30" / "ComplexityThirtyData.lean").read_text()
    raw, width, prefix = scan.combined(DEVICE)
    pre = cells(scan.CHARGE)
    marker = scan._input(DEVICE)
    cost, short = scan.trigger._pass(scan.SHORT_PREFIX, scan.trigger.REGISTER[0])
    if (cost, len(short), len(pre), width, len(prefix)) != (33, 40, 18230, 13046, 10116):
        raise ValueError("incorrect dimensions")
    if image(int(pre[::-1], 2), len(pre), short) != scan.Q*940 + marker:
        raise ValueError("initial marker")
    for name, value in (("stretched", int(pre[::-1], 2)), ("marker", pack(marker)),
                        ("fieldBits", raw), ("prefixBits", pack(prefix))):
        block = src.split(f"def {name} : Nat :=", 1)[1].split("\n\n", 1)[0]
        chunks = re.findall("0x[0-9a-f]+", block)
        if sum(int(c, 16) << (4096*i) for i, c in enumerate(chunks)) != value:
            raise ValueError(("initial field disagrees with the construction", name))
    table = src.split("def entries :", 1)[1].split("def code", 1)[0]
    triples = re.findall(r"\((\d+),(\d+),(\d+)\)", table)
    if tuple(tuple(map(int, row)) for row in triples) != entries():
        raise ValueError("the recovered transitions and Lean table differ")


def actions(index, vertex):
    """Compile one vertex into elementary signed counter instructions."""
    if not all(0 <= i < N for i in (index, vertex.low, vertex.high)) or vertex.key < 0:
        raise ValueError("invalid vertex")
    after = N-1-index
    delta = DEVICE.shift-DEVICE.first
    a, b = (DEVICE.positions[after+i]+delta for i in (vertex.low, vertex.high))
    choose = flow.Inst(vertex.key, "1111", "0001" if a <= b else "0010")
    return ([ON]*min(a, b) + [choose] + [ON]*abs(a-b) + [PAD]*(CAP-max(a, b))
            + [DEBIT]*DEVICE.shift + [PAD]*(CAP-DEVICE.shift))


def run(layers, data):
    """Execute a program from slot zero, reporting the state at every layer."""
    if any(bit not in (0, 1) for bit in data):
        raise ValueError("inputs must be binary")
    transitions = {}
    for pos, held, port in entries():
        extra, hot = scan._correct(DEVICE, port+1)
        transitions[pos] = held+extra, hot
    count = 0
    states = []
    for layer in layers:
        if len(layer) != N:
            raise ValueError("expected thirty vertices per layer")
        for i, branch in enumerate(layer):
            if branch.key >= len(data):
                raise ValueError("missing input")
            count, flag = transitions[count]
            for op in actions(i, branch):
                count, flag = op.update(count, flag, 0 if op.key is None else data[op.key])
            if flag:
                raise RuntimeError("armed flag at instruction boundary")
        states.append(DEVICE.positions.index(count))
    return states


if __name__ == "__main__":
    verify()
    print("Reconstructed all", len(entries()), "transitions")
    print("Per layer", TICKS, "ticks and", WIDTH, "rays")
    program = [tuple(Branch(i, (i+1) % N, (i+7) % N) for i in range(N))]*7
    print("States after seven layers", run(program, (0, 1, 0)*10))
