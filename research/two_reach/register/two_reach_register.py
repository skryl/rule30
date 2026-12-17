"""A carried two-bit register with arbitrary branches on live five-cycle tests."""
from functools import lru_cache
from itertools import permutations, product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two_reach.race.two_reach_race import EQUALITY, pins, schedule


ENCODE = (0, 1, 3, 4)
SPARE = 2
ID = tuple(range(5))


def then(f, g):
    return tuple(g[i] for i in f)


def turn(p):
    """Conjugate the event rotation by the chosen five-state permutation."""
    return tuple(p[(p.index(i)+1) % 5] for i in ID)


def join(first, second):
    return first[:-1]+(then(first[-1], second[0]),)+second[1:]


def apply(code, event, s):
    state = code[0][ENCODE[s]]
    for layer in code[1:]:
        state = layer[(state+event) % 5]
    return ENCODE.index(state)


def options(length):
    """One or two rotations, then merge the spare with a chosen state."""
    cycles = {}
    for order in permutations(ENCODE):
        p = order+(SPARE,)
        cycles[turn(p)] = (tuple(p.index(i) for i in ID), p)
    words = {ID: (ID,)}
    for _ in range(length):
        new = {}
        for x, p in words.items():
            for y, q in cycles.items():
                new.setdefault(then(x, y), join(p, q))
        words = new
    out = {}
    for word in words.values():
        for sink in ENCODE:
            merge = (tuple(sink if i == SPARE else i for i in ID),)
            code = join(word, merge)
            out.setdefault(tuple(apply(code, True, j) for j in range(4)), code)
    return out


@lru_cache(maxsize=1)
def library():
    """All 256 updates with exactly three copies of the query."""
    a, b = options(1), options(2)
    result = {}
    for style in ((a, a, a), (b, a)):
        words = {tuple(range(4)): (ID,)}
        for stage in style:
            dest = {}
            for f, u in words.items():
                for g, v in stage.items():
                    dest.setdefault(then(f, g), join(u, v))
            words = dest
        for f, u in words.items():
            result.setdefault(f, u)
    assert len(result) == 256
    return result


def certificate():
    for f in product(range(4), repeat=4):
        code = library()[f]
        yield sum(i << (3*(5*j+k)) for j, op in enumerate(code) for k, i in enumerate(op))


def condition(f, positive):
    maps = library()[tuple(f)]
    if positive:
        return maps
    # Map x through negation, a controlled increment and x -> 1-x.
    # Fold both boundary transforms into neighboring constant maps.
    before, after = tuple(-i % 5 for i in ID), tuple((1-i) % 5 for i in ID)
    return (then(maps[0], before), *(
        then(then(after, u), before) for u in maps[1:-1]), then(after, maps[-1]))


def circuit(query, no, yes):
    """Six tests and seven 130-tick maps, independent of outcomes."""
    layers = join(condition(no, False), condition(yes, True))
    for j, layer in enumerate(layers):
        if j:
            yield from query
        yield from codes(compile_map(layer))


def instruction(query, no, yes):
    """Add the two-turn marker and its inverse to the conditional update."""
    query = tuple(query)
    marker = (140453, 140453)
    recover = tuple(codes(compile_map((3, 4, 0, 1, 2))))
    return marker + recover + tuple(circuit(query, no, yes))


def coincidence(x, y, h):
    word, _ = schedule(x, y, h, EQUALITY)
    return tuple(v for bit in word for v in SLOTS[bit])


def first(x, h):
    word = (x.value(pin[1]) if isinstance(pin, tuple) else pin for pin in pins(x.shape, h, 0))
    return tuple(v for bit in word for v in SLOTS[bit])


def decision(x, y, h, no, yes):
    return instruction(coincidence(x, y, h), no, yes)


ORDERS = (ID, (0, 4, 3, 2, 1), (0, 2, 1, 4, 3), (0, 3, 4, 1, 2),
          (0, 3, 1, 2, 4), (0, 4, 2, 1, 3))


def rotate(query, cycle, complement=False):
    order = ORDERS[cycle]
    before = tuple(order.index(i) for i in ID)
    after = tuple((i+1) % 5 for i in order) if complement else order
    return tuple(codes(compile_map(before))) + query + tuple(codes(compile_map(after)))


def both(x, y):
    return rotate(x, 5) + rotate(y, 3) + rotate(x, 4) + rotate(y, 2)


def card(queries, no, yes):
    """Expand four independently addressed tests without evaluating their answers."""
    queries = tuple(tuple(q) for q in queries)
    if len(queries) != 4 or len(no) != 4 or len(yes) != 4:
        raise ValueError("supply exactly four questions and four pairs of targets")
    phases = [(rotate(q, 1, True), rotate(q, 0)) for q in queries]
    for m in range(16):
        a, b, c, d = (choice[(m >> i) & 1] for i, choice in enumerate(phases))
        targets = tuple((yes if m >> i & 1 else no)[i] for i in range(4))
        yield instruction(both(both(a, b), both(c, d)), tuple(range(4)), targets)


def patch(instructions, state, backend="auto"):
    """Finite zero-exterior prefix. The packet is independent of the controller."""
    if state not in range(4):
        raise ValueError("expected a register in 0 through 3")
    turns = tuple(v for word in instructions for v in word)
    tape = fast(turns, 0, 1, backend)[-19*len(turns):] if turns else ""
    return Row(tape+f"{PACKETS[ENCODE[state]]:08b}"[::-1], -len(tape))


def replay(instructions, state, edit=None, backend="auto"):
    """Read all three physical sites and check the whole carried packet."""
    instructions = tuple(instructions)
    if edit is not None and edit not in range(len(instructions)):
        raise ValueError("expected an instruction index")
    row = patch(instructions, state, backend)
    turns = 0
    windows = [(0, 0, 8)]
    for word in instructions:
        turns += len(word)
        windows.append((13*turns, -6*turns, 8))
    flip = None if edit is None else (windows[edit][0], windows[edit][1]+7)
    _, raw = sample(row, windows, backend, flip=flip)
    result = []
    for word in raw:
        s = 2*int(word[4])+int(word[7])
        if int(word[::-1], 2) != PACKETS[ENCODE[s]] or int(word[5]) != int(s != 0):
            raise AssertionError(f"malformed register packet {word!r}")
        result.append(s)
    return tuple(result)
