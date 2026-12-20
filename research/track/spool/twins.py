"""Two live Twin instructions from the six-layer Rule 30 strip.

The strip and every mask depend only on the starting program label,
an individual source symbol and a finite combination of control bits.
Use run lengths for zero and P blocks and skip repeated neutral tiles
only after checking their actual 5- and 6-row transfers. Independently
check the complete cyclic-tag tape, not just the visible token counts.

This is a compressed replay of the eastern display. The western
stationary alarm is an independent circuit on the same initial row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import chain

from research.double_relay.bobbin_universal_binary.double_relay_bobbin_universal_binary import (
    PROGRAM, State, tape,
)
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout
from research.double_relay_bobbin_track.twin.double_relay_bobbin_track_twin import read, rows
from research.track.spool import duo
from research.track.spool.quad import ADJUST, EAST, LEAD, cross, neutral, token


DEMO = (("decX", 1, 2), ("decX", 2, 3), ("incX", 2), ("halt",))


def symbols(pc, left, right):
    """One symbol per input token, a seam, and a final marker.

    Shadow codes on the right are wiring tags only. They name real,
    non-leading token frames in the original binary tape.
    """
    n = 9*pc
    if not left or not right or not set(left+right) <= {0, 1, 2}:
        raise ValueError("each bank needs X, Y and optional blanks")
    letters = (*[n+t for t in left], n+3, *[n+t for t in right])
    tags = list(duo.mark(letters))
    for i in range(len(left)+1, len(letters)):
        tags[i] -= 1
    return letters, tuple(tags)


def atom(t):
    tagged = t >= 3 and t % 3 == 0
    return tagged or t == 2, ((t+1 if tagged else t, 1),)


def carry(layout, chunk):
    return sum(duo.event(layout, t)*k for t, k in chunk) % 2


def walk(layout, mode, bit, chunk):
    """Expand a fixed fragment, with multiplicity only on inert junk."""
    out = []
    for s, count in chunk:
        if not count:
            continue
        expansion = duo.expand(layout, duo.lane(mode, bit), s)
        if s:
            if count != 1:
                raise AssertionError("non-junk token repeated")
            out.extend(expansion)
            bit ^= duo.event(layout, s)
        else:
            (_, copies), = expansion
            out.append((0, count*copies))
    return tuple(out)


def block(layout, pc, branch, bit, part):
    """The descendants of one symbol after a *whole* instruction."""
    after, chunk = part
    mode = layout.table[9*pc].kind
    tmp = walk(layout, (mode, 0), bit, chunk)
    if mode == "prefix":
        tmp = walk(layout, ("broadcast", branch), after and branch, tmp)
    return after, tmp


def gate(layout, pc, g, t):
    """The physical D4 gate indexed only by the slot and strip."""
    initial = atom(t)
    lo = carry(layout, initial[1])

    def hi(bit):
        return carry(layout, block(layout, pc, g, bit, initial)[1])

    correction = (1-hi(1), hi(0)) if lo else (hi(0), hi(1))
    return token(1-lo) + ADJUST[correction]


def records(layout, pc, tags, seam):
    state, _ = cross(EAST, LEAD[0])
    for g in (0, 1):
        slots, gates = [], []
        for i, t in enumerate(tags):
            if i == seam:
                first = neutral(state[:5], 0)[6]
                second = neutral(state, 0)[12]
            q = duo.enabled(state, False)
            if duo.enabled(state, True) != q % 2:
                raise AssertionError("incompatible fifth and sixth taps")
            slots.append((t, q % 2, q//2))
            gates.append(gate(layout, pc, g, t))
            state, _ = cross(state, gates[-1])
        yield duo.Record(tuple(slots), first, second, tuple(gates))
        if not g:
            state, _ = cross(state, duo.RESET)


def raw(layout, part):
    """Return compressed raw blocks, with negative counts for zero runs."""
    for s, count in part[1]:
        if s:
            if count != 1:
                raise AssertionError("non-junk token repeated")
            yield -s
            yield 1
            yield s-layout.width[s]
        else:
            yield count


def target(table, pc, g):
    op, *args = table[pc]
    return args[g if op.startswith("dec") else 0]


def screens(table, layout, pc, panels):
    """Select local finite masks using only raw physical control bits."""
    g = panels[0].first
    b = panels[g].second
    if panels[1].first != g:
        raise AssertionError("strip disagreement on first test")
    pc1 = target(table, pc, g)
    if table[pc1][0] == "halt":
        raise ValueError("second instruction is stopped")
    out = ([], [], [])
    for t, lo, hi in panels[g].slots:
        first = atom(t)
        next1 = block(layout, pc, g, lo, first)
        next2 = block(layout, pc1, b, hi, next1)
        for parts, part in zip(out, (first, next1, next2)):
            parts.append(tuple(raw(layout, part)))
    return out


@dataclass(frozen=True)
class Result:
    labels: tuple
    sizes: tuple
    pops: tuple
    controls: tuple
    count: int
    commands: tuple
    stopped: bool


def replay(table, pc, left, right):
    left, right = tuple(left), tuple(right)
    layout = Layout(rows(table))
    if table[pc][0] == "halt":
        raise ValueError("first instruction is stopped")
    letters, tags = symbols(pc, left, right)
    panels = tuple(records(layout, pc, tags, len(left)))
    frames = screens(table, layout, pc, panels)
    g = panels[0].first
    pair = g, panels[g].second

    # Independent reference. Apply the cyclic-tag selectors to literal
    # runs of zero and P. Compare *every* run at both boundaries.
    word = tape.initial(layout, letters)
    labels, sizes, counts, prices = [], [], [], []
    for i, frame in enumerate(frames):
        if duo.compact(chain.from_iterable(frame)) != duo.compact(duo.source_runs(word)):
            raise AssertionError(f"raw mismatch at instruction {i}")
        state = read(layout, word).state()
        labels.append(state)
        sizes.append(word.bits)
        if i == 2:
            break
        op = table[state.pc][0]
        if pair[i] != int((state.x if op.endswith("X") else state.y) == 0):
            raise AssertionError("physical decision disagrees with counter")
        counts.append(2 if op.startswith("dec") else 1)
        prices.append(0)
        for _ in range(counts[-1]):
            result = tape.advance(layout, word)
            prices[-1] += result.commands
            word = result.word
    return Result(tuple(labels), tuple(sizes), tuple(prices), pair, len(tags),
                  tuple(counts), table[labels[-1].pc][0] == "halt")


def bank(x, y, capacity=None):
    if min(x, y) < 0:
        raise ValueError("negative counter")
    active = (0,)*(1 << x) + (1,)*(1 << y)
    if capacity is None:
        return active
    if len(active) > capacity:
        raise ValueError("bank too short")
    return active + (2,)*(capacity-len(active))


def example(x=1, y=0, capacity=None, pc=None):
    u = bank(x, y, capacity)
    return replay(DEMO if pc is None else PROGRAM, 0 if pc is None else pc, u, u)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--capacity", type=int, help="pad each bank with blank tokens")
    parser.add_argument("--pc", type=int, help="use this fixed interpreter label")
    args = parser.parse_args()
    result = example(args.x, args.y, args.capacity, args.pc)
    for i, state in enumerate(result.labels):
        print(f"{state}    {result.sizes[i]:,} bits    {sum(result.pops[:i]):,} CTS pops")
    print(f"{result.count} slots per strip, raw branch tests {result.controls}")
    print(f"Track commands per instruction {result.commands}, stopped after two {result.stopped}")


if __name__ == "__main__":
    main()
