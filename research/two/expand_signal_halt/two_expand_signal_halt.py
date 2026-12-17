"""One orbit reports a complete successor date and a separate halt flag."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.two.expand_signal.two_expand_signal import GATES, MASK, PATTERN, ticks, western, window
from research.two.expand_signal_record.two_expand_signal_record import Instruction, State, install, read

BELL = 0x350cde28c82d88b9ee3fd0c3d13cffbeef44f6509a2a2582464
SWITCH = {(True, True): "SS", (False, False): "SF",
          (True, False): "FF", (False, True): "HF"}


class Reports(NamedTuple):
    messages: tuple
    halts: tuple
    deadline: int


def ending(program, pc):
    kind, yes, no = program[pc]
    if kind == "halt":
        yes = no = pc
    elif kind in ("incX", "incY"):
        no = yes
    return SWITCH[program[yes].kind == "halt", program[no].kind == "halt"]


def commands(program, state, k=0):
    strip = install(program, state, k)
    return strip.commands() + "H" + ending(program, state.pc)


def _scan(row, offset, count):
    records = []
    halts = []
    for i in range(count):
        word = (row >> (offset-201)) & MASK
        if word == PATTERN:
            records.append(i)
        if word == BELL:
            halts.append(i)
        row = (row << 1) ^ (row | (row >> 1))
    return row, records, halts


def raw(code, edit=None):
    """An uninterrupted light cone including 34 ticks of the final state."""
    deadline = sum(ticks(GATES[c]) for c in code)
    width = deadline + 34 + 201
    row = western(code, width) | (87 << width)
    if edit is None:
        edit = deadline+35
    if not 0 <= edit <= deadline+35:
        raise ValueError("invalid intervention time")
    row, a, b = _scan(row, width, edit)
    row ^= 1 << (width-4)
    _, c, d = _scan(row, width, deadline+35-edit)
    return Reports(tuple(a + [edit+i for i in c]), tuple(b + [edit+i for i in d]), deadline)


@lru_cache(maxsize=2048)
def _transition(prefix, port, flip):
    row = window(prefix) | (port << 384)
    if flip:
        row ^= 1 << 380
    count = ticks(GATES[prefix[0]]) if prefix else 35
    row, a, b = _scan(row, 384, count)
    return count, (row >> 384) & 8191, tuple(a), tuple(b)


def intervention(code):
    """Locate the one-cell edit using the physical port before the last two gates.

    The code must come from commands(). Only the prefix is replayed. An
    incoming one permits changing F to S immediately. Otherwise the next
    gate receives a one. The index addresses a handoff, as in replay().
    """
    j = code.index("H") - 3
    if j < 0 or code[j:j+3] not in ("FFF", "SFF"):
        raise ValueError("expected an installed decision strip")
    port = 87
    for i in range(j):
        _, port, _, _ = _transition(code[i:i+3], port, False)
    return j if code[j] == "F" and port & 1 else j + 1


def replay(code, edit=None):
    """Sample both words at every command tick, then three latch phases."""
    if edit is not None and (not 0 <= edit < len(code) or code[edit] != "F"):
        raise ValueError("edit must address a flip gate")
    port = 87
    records = []
    halts = []
    t = 0
    for i in range(len(code)+1):
        count, port, a, b = _transition(code[i:i+3], port, edit == i)
        if a:
            records.extend(t+j for j in a)
        if b:
            halts.extend(t+j for j in b)
        t += count
    return Reports(tuple(records), tuple(halts), t-35)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 1, 2), Instruction("incY", 0), Instruction("halt"))
    report = replay(commands(table, State(0, args.x, args.y)))
    print(report)
    print(read(len(table), report.messages[0]))
