"""Compare two authentic eight-phase Script entries with a common guard.

The packed words are genuine. No astronomical physical times are simulated.
"""
from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.copper.verse.copper_verse import Visit, rank, read
from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import layout, panel
from research.two_ray.overview.two_ray import State, validate


def guard(program, state):
    """Enter the supplied label after Y has been rebuilt from zero."""
    validate(program, state)
    base = 3 + state.y
    target = base + state.pc
    head = (("decX", 1, 2), ("decY", 0, 3 if state.y else target), ("halt",))
    setup = tuple(("incY", i + 1 if i + 1 < base else target) for i in range(3, base))
    moved = tuple((op, *(j + base for j in jumps)) for op, *jumps in program)
    return head + setup + moved


def initial(state, r, signal):
    if r < 0:
        raise ValueError("negative guard size")
    large = r + state.x + 1
    return State(0, r, large) if signal else State(0, large, r)


def observe(program, state, r, signal):
    _, x, y = initial(state, r, signal)
    table = layout()
    word = panel(table, deck.initial(table, 0, (x, y, 0), deck.tape(guard(program, state))))
    stride, offset = table.lanes["even"]
    unit = word.bits & -word.bits
    if stride != 4 * unit or word.bits // unit % 4 != 1:
        raise AssertionError("unexpected lane")
    depth = unit.bit_length()-1
    count = (1 + (1 << r)) * (table.N + 16 * table.B)
    i = count // stride + 3 + 3 * (13+2)
    k = rank(depth, word.bits // unit, i)
    return Visit(word.bits, depth, i, k, read(word, stride * i + offset))
