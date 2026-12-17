"""All sixteen-state maps compiled into 816 fixed-clock letters."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge import tag_relay_apex_bridge as bridge
from research.tag_relay_apex.launch.tag_relay_apex_launch import load

SCRIPTS = {"E": bridge.SHORT["even"], "O": bridge.SHORT["odd"], "D": bridge.SHORT["drop"]}
TABLES = {k: tuple(bridge.station(v, i) for i in range(16)) for k, v in SCRIPTS.items()}
PERIOD = 26612
TICKS = 816 * PERIOD

# First letter, 50 binary letters (low bit first), and the endpoints.
# D denotes a merge, the other starts denote swaps, including 0 <-> 0.
CARDS = (
    ("E", 0x0006524765247, 0, 0),
    ("O", 0x271f21829d553, 1, 2),
    ("E", 0x157f82658a215, 0, 1),
    ("O", 0x05d3ac242634e, 1, 2),
    ("E", 0x2e71c4a0e8009, 1, 2),
    ("O", 0x00bd77a31ce5a, 1, 2),
    ("O", 0x1cc53ba3463c8, 1, 2),
    ("D", 0x0eef4c113c855, 1, 7),
    ("D", 0x15472432c11f7, 7, 1),
    ("D", 0x247bb699d684a, 1, 7),
    ("D", 0x11ad4dc311636, 7, 1),
    ("D", 0x1ccdb56502b4f, 1, 7),
    ("D", 0x0451df2cd12d5, 1, 7),
    ("D", 0x3e26002d10f73, 1, 7),
    ("D", 0x0a849f7536ce1, 7, 1),
    ("D", 0x1295b6c67f58e, 1, 7),
    ("D", 0x08e507f5cbdd3, 1, 7),
    ("D", 0x11ed023beb6ff, 1, 7),
    ("D", 0x30ae91b544532, 1, 7),
    ("D", 0x3481a0898be51, 1, 7),
    ("D", 0x180fe599b2b5a, 1, 7),
)
IDENTITY = tuple(range(16))


def body(card):
    first, bits, _, _ = card
    return first + "".join("EO"[(bits >> i) & 1] for i in range(50))


def action(script, phase):
    for c in script:
        phase = TABLES[c][phase]
    return phase


def table(script):
    return tuple(action(script, i) for i in range(16))


@lru_cache(maxsize=1)
def pointers():
    """Find each pair by the shortest suffix of a certified word."""
    found = {}
    for index, card in enumerate(CARDS[1:], 1):
        first, _, a, b = card
        script = body(card)
        for r in range(51):
            suffix = table(script[51-r:])
            pair = suffix.index(a), suffix.index(b)
            keys = (pair,) if first == "D" else (pair, pair[::-1])
            for i, j in keys:
                k = first == "D", i, j
                found[k] = min(found.get(k, (51, 0)), (r, index))
    return found


def slot(merge, a, b):
    """Use one 51-letter rotation for a swap or a directed merge."""
    if a not in range(16) or b not in range(16):
        raise ValueError("expected two phases in 0..15")
    r, index = (0, 0) if a == b else pointers()[merge, a, b]
    script = body(CARDS[index])
    return script[51-r:] + script[:51-r]


def compile(outputs):
    """Install a fresh target by a swap or revisit an occupied one by a merge."""
    outputs = tuple(outputs)
    if len(outputs) != 16 or any(y not in range(16) for y in outputs):
        raise ValueError("expected a map from 0..15 to 0..15")
    script = ""
    for i, y in enumerate(outputs):
        script += slot(y in outputs[:i], action(script, i), y)
    return script


def board(script, phase, future="", *, left="0", right="0", backend="auto"):
    """Load a whole script in one western tape, leaving both exteriors free."""
    if phase not in range(16):
        raise ValueError("expected an input phase in 0..15")
    tape = future
    for c in reversed(script):
        tape = load(bridge.target(SCRIPTS[c], tape, backend), backend)
    if len(tape) != len(future)+PERIOD*len(script):
        raise AssertionError("wrong tape length")
    return Row(tape+word(PHASES[phase], WIDTHS[phase]), -len(tape), left, right)


def replay(script, phase, future="", *, left="0", right="0", backend="auto"):
    """Check every shell in a raw unedited Rule 30 orbit."""
    row = board(script, phase, future, left=left, right=right, backend=backend)
    path, points, predicted = [phase], [], []
    for t, c in enumerate(script, 1):
        phase = TABLES[c][phase]
        path.append(phase)
        points.append((t*PERIOD, 0, WIDTHS[phase]))
        predicted.append(word(PHASES[phase], WIDTHS[phase]))
    if future:
        points.append((PERIOD*len(script), -len(future), len(future)))
        predicted.append(future)
    if not points:
        points.append((0, 0, WIDTHS[phase]))
        predicted.append(word(PHASES[phase], WIDTHS[phase]))
    name, data = sample(row, points, backend)
    if data != predicted:
        fail = next(i for i, (x, y) in enumerate(zip(data, predicted)) if x != y)
        raise AssertionError((points[fail], data[fail], predicted[fail]))
    return name, PERIOD*len(script), tuple(path)


if __name__ == "__main__":
    for outputs in (IDENTITY, (0,)*16, tuple(i*i % 16 for i in range(16))):
        script = compile(outputs)
        assert table(script) == outputs
        print(len(script), script.count("D"), PERIOD*len(script), outputs)
