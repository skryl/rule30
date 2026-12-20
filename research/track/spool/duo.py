"""Two full Track commands via six physical Rule 30 inverse layers.

Use compressed exact runs of the common word P or zero. Repeated neutral
panels are skipped after checking their actual transfers. Each slot mask
has one entry per output bit, so this replay keeps the repetition count
symbolic. No simulated carry or source trajectory initializes a strip.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from itertools import chain

from research.double_relay.bobbin_universal_binary.double_relay_bobbin_universal_binary import (
    Binary, PROGRAM, State, counter, index, tape,
)
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import mark
from research.track.spool.quad import ADJUST, EAST, LEAD, TERMINAL, bits, cross, neutral, token


RESET = TERMINAL + bits("001001001100")
DEMO = (("decX", 1, 2), ("incX", 1), ("halt",))


def label(layout, s):
    return layout.table[s//3-1].kind if s >= 3 else "localStep"


def event(layout, s):
    if s < 3 or s % 3 == 0:
        return 0
    row = layout.table[s//3-1]
    return int(s % 3 == 2 if row.kind == "halt" else row.flag)


def lane(mode, low):
    kind, signal = mode
    if kind == "halt":
        return "rest" if low else "stop"
    if kind == "prefix" and low:
        return "odd"
    if kind == "broadcast" and signal:
        return "after" if low else "before"
    return "even"


def gate(layout, g, s):
    """Fixed 76-cell gate chosen from this symbol and the strip number."""
    lo = event(layout, s)

    def hi(b):
        return sum(event(layout, t)
                   for t in layout._parts(lane((label(layout, s), g), b), s)) % 2

    correction = (1-hi(1), hi(0)) if lo else (hi(0), hi(1))
    return token(1-lo) + ADJUST[correction]


@cache
def enabled(state, middle):
    """Read a complete one-hot group, checking both tap values.

    All unoccupied symbol segments have exactly the same transfer.
    Within the occupied segment, tile 0 is a header. All later tiles
    emit the mask under exactly the same physical carry.
    """
    active = []
    for bit in (0, 1):
        obs = neutral(state[:5] if middle else state, bit)
        for q in range(2 if middle else 4):
            j = 76*(q if middle else -q % 4)
            high, low = (33, 7) if middle else (35, 18)
            if obs[j+low]:
                raise AssertionError("nonzero low tap")
            if obs[j+high]:
                if not bit:
                    raise AssertionError("vacant symbol selected")
                active.append(q)
    q, = active
    return q


@dataclass(frozen=True)
class Record:
    slots: tuple
    first: int
    second: int
    gates: tuple


def records(layout, symbols):
    state, _ = cross(EAST, LEAD[0])
    for g in (0, 1):
        slots, gates = [], []
        for s in symbols:
            low, q = enabled(state, True), enabled(state, False)
            if low != q % 2:
                raise AssertionError("mismatched panel controls")
            slots.append((s, low, q//2))
            gates.append(gate(layout, g, s))
            state, _ = cross(state, gates[-1])
        _, fifth = cross(state[:5], TERMINAL)
        _, sixth = cross(state, TERMINAL)
        if fifth[6] != sixth[40]:
            raise AssertionError("mismatched branch controls")
        yield Record(tuple(slots), fifth[6], sixth[12], tuple(gates))
        state, _ = cross(state, RESET)


def padding(layout, lane_name, s):
    stride, offset = layout.lanes[lane_name]
    left = (s+stride-1-offset)//stride
    right = (layout.width[s]-s+stride-1-(offset-s) % stride)//stride
    return left, right


def expand(layout, lane_name, s):
    """One output frame with a single repeated junk section."""
    stride, _ = layout.lanes[lane_name]
    if not s:
        return ((0, layout.N//stride),)
    a, b = padding(layout, lane_name, s)
    head, *tail = layout._parts(lane_name, s)
    junk = layout.N//stride+a+b-sum(layout.width[t]+1 for t in (head, *tail))
    if junk < 0:
        raise AssertionError("invalid live frame")
    return ((head, 1), (0, junk), *((t, 1) for t in tail))


def mask(layout, lane_name, s):
    a, b = padding(layout, lane_name, s)
    return (-a, *layout.payload(lane_name, s), -b)


def second_mask(layout, mode, next_mode, slot):
    s, low, high = slot
    for t, count in expand(layout, lane(mode, low), s):
        part = mask(layout, lane(next_mode, high), t)
        if not t:
            # Junk contributes no event and one repeated run.
            value, = (n for n in part if n)
            yield count*value
        else:
            yield from part
            high ^= event(layout, t)


def length(layout, runs):
    return sum(n*layout.N if n > 0 else -n for n in runs)


def compact(runs):
    """Canonical list of consecutive P-blocks or zero bits."""
    out = []
    for n in runs:
        if n:
            if out and (out[-1] > 0) == (n > 0):
                out[-1] += n
            else:
                out.append(n)
    return tuple(out)


def source_runs(root):
    if root.children:
        for child in root.children:
            yield from source_runs(child)
    else:
        yield root.blocks or -root.bits


def observed(layout, panels):
    start = tuple((-s, 1, s-layout.width[s]) for s, _, _ in panels[0].slots)
    record = panels[panels[0].first]
    first, _, _ = panels[0].slots[0]
    mode = label(layout, first), panels[0].first
    head = expand(layout, lane(mode, 0), first)[0][0]
    next_mode = label(layout, head), record.second
    one = tuple(mask(layout, lane(mode, low), s) for s, low, _ in record.slots)
    two = tuple(tuple(second_mask(layout, mode, next_mode, slot)) for slot in record.slots)
    return start, one, two


def one_layer(before, state, word):
    before, row = cross(before, word)
    state, out = cross(state, row)
    return before, state, out


def neutral_pass(before, state):
    for bit in (0, 1):
        after, _ = cross(state, neutral(before, bit))
        if after != state:
            raise AssertionError("unverified repeated tile")


def edited(panels, location):
    """Delete one high in the actual first display, then reapply one layer."""
    target, low = location
    before, state, _ = one_layer(EAST[:5], EAST[5:], LEAD[0])
    for g, rec in enumerate(panels):
        for i, tail in enumerate(rec.gates):
            neutral_pass(before, state)
            if g == panels[0].first and i == target:
                row = neutral(before, 1)
                k = 76*low+33
                if not row[k]:
                    raise AssertionError("target is not high")
                state, _ = cross(state, row[:k] + (0,) + row[k+1:])
                neutral_pass(before, state)
            before, state, _ = one_layer(before, state, tail)
        _, _, end = one_layer(before, state, TERMINAL)
        if end[40] != rec.first:
            raise AssertionError("strip choice changed")
        if g == panels[0].first:
            return end[12]
        before, state, _ = one_layer(before, state, RESET)


@dataclass(frozen=True)
class Result:
    modes: tuple
    bits: tuple
    pops: tuple
    flags: tuple
    selected: int
    symbol_slot: int
    local_bit: int
    reversed: int


def replay(layout, letters):
    """Compare every compressed raw bit with independent selector runs."""
    panels = tuple(records(layout, mark(letters)))
    displays = observed(layout, panels)
    root = tape.initial(layout, letters)
    first = tape.advance(layout, root)
    second = tape.advance(layout, first.word)
    for screen, word in zip(displays, (root, first.word, second.word)):
        if compact(chain.from_iterable(screen)) != compact(source_runs(word)):
            raise AssertionError("raw output differs from literal substitution")
    bitsizes = root.bits, first.word.bits, second.word.bits
    a = panels[0].first
    b = panels[a].second
    states = tape.read(layout, first.word), tape.read(layout, second.word)
    if not states[1]:
        raise ValueError("the second command must be live for the pin diagnostic")
    modes = tuple(layout.table[w[0]].kind for w in (letters, *states))
    stride = 4*(first.word.bits & -first.word.bits)
    selected = stride*(3+3*states[1][0])+stride//2
    if not tape.source_bit(layout, first.word, 8*selected+1):
        raise AssertionError("the next head is missing")
    k = selected
    for j, part in enumerate(displays[1]):
        n = length(layout, part)
        if k < n:
            break
        k -= n
    else:
        raise AssertionError("selected index outside display")
    low = panels[a].slots[j][1]
    changed = edited(panels, (j, low))
    if b == changed:
        raise AssertionError("intervention did not change broadcast")
    return Result(modes, bitsizes, (first.commands, second.commands),
                  (a, b), selected, j, k, changed)


def example(x, y, pc=None):
    table = DEMO if pc is None else PROGRAM
    initial = State(0 if pc is None else pc, x, y)
    layout = Binary(table)
    letters = tuple(map(index, counter.encode(initial)))
    if layout.table[letters[0]].kind == "halt":
        raise ValueError("start at a live instruction")
    return replay(layout, letters)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=1)
    parser.add_argument("--pc", type=int, help="use the fixed interpreter at this label")
    args = parser.parse_args()
    result = example(args.x, args.y, args.pc)
    for j, (kind, size) in enumerate(zip(result.modes, result.bits)):
        print(f"state {j}   {kind:10}   {size:,} raw bits   {sum(result.pops[:j]):,} CTS pops")
    print(f"cut first bit #{result.selected:,} at slot {result.symbol_slot}, local bit {result.local_bit:,}")
    print(f"raw second decision {result.flags[1]}  after single-site flip {result.reversed}")


if __name__ == "__main__":
    main()
