"""A programmed list of two-contact Queue jobs and a stationary oscillator."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_column.compass_queue_flare_column import clock_break, watch
from research.compass_queue.flare_focus.compass_queue_flare_focus import LEFT, _inverse as pull
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.spruce.hidden_tile_spruce import packet, walk
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


PERIOD = 1668
STRIDE = 1181
LIFT = 1100
HEADER = 0x24312
MASKS = ((118, 80), (512, 112), (848, 414), (174, 1028),
         (82, 484), (458, 1040), (594, 644), (112, 1156),
         (38, 1422), (342, 254), (452, 1336), (216, 286),
         (582, 316), (206, 104), (402, 172), (282, 146))
PRIMERS = (
    0xb72307ad8c4c63fbff0aa812532a44d2b587406179eed82d8e2c711ecd05bb0bfe6b4dd6beb85bf468aeca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f,
    0xc9e946f396c87e66e6d1d3e1b0d049cc86da113513d67aee34439e4ef9d0144b627c422d2ec60b611bc01a9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f654fb2a7d953eca9f,
)


@lru_cache(maxsize=2)
def inlet(b):
    return packet(LIFT, PRIMERS[b])


@lru_cache(maxsize=1)
def field():
    """Combine the 71 independent western inverses for a faster replay."""
    z = width = 0
    for _ in range(71):
        for pair in (1, 2)*4:
            z = pull(z, width, pair)
        z |= 282 << width
        width += 9
    word = f"{z:0{width}b}"[::-1]
    clock = []
    for _ in range(568):
        clock.append(str(z & 3))
        z ^= (z >> 1) | (z >> 2)
    return "".join(clock), word


def extend(target, ticks, prefix):
    clock, word = prefix
    return _inverse(target, ticks, clock)[4*ticks:] + word


@lru_cache(maxsize=8)
def lower(cards):
    """Only card count, opcodes and fresh operands enter this pass."""
    address = 142+14456*len(cards)
    text = "".join(bit(37+i-address) for i in range(9, address))
    text += f"{9937:017b}"[::-1]
    for gate, b in reversed(cards):
        if text[-1] != "0":
            raise AssertionError("missing selector guard")
        text = extend(text[:-1], 568, field())
        text += f"{MASKS[gate][b]:011b}"[::-1]
        text = extend(text, 1100, inlet(b))
    return text


def board(a, cards):
    if a not in (0, 1) or any(g not in range(16) or b not in (0, 1) for g, b in cards):
        raise ValueError("expected an initial bit and cards (table from 0 to 15, bit)")
    text = lower(tuple(cards))+str(int(a))
    if len(text) != 151+15637*len(cards):
        raise AssertionError("incorrect extent")
    return Row(text, 9, LEFT)


def expected(u):
    return f"{(walk(HEADER, u) >> 1):017b}"[::-1]


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    selectors: str
    launches: tuple
    changes: tuple
    missing: int | None
    alarm: int | None


def replay(a, cards, *, edit=None, backend="auto", short=False):
    """edit=(card number, first toggle, second toggle) is a separate run."""
    row = board(a, cards)
    k = len(cards)
    if edit is not None and not 0 <= edit[0] < k:
        raise ValueError("edit outside the card list")
    pins = []
    changes = []
    answers = []
    dates = []
    z = int(a)
    for i, (gate, b) in enumerate(cards):
        t, j = PERIOD*i, 159+15637*k-STRIDE*i
        d = 1 if z else 3
        e, f = edit[1:] if edit and edit[0] == i else (0, 0)
        pins.append((t, j, 1))
        pins.append((t+LIFT, j-1076, 17))
        pins.append((t+LIFT+d, j-1076+d, 17))
        if e:
            changes.append((t+LIFT, j-1063))
        if f:
            changes.append((t+LIFT+d, j-1067+d))
        dates.append(t+LIFT+d)
        answers.append(z)
        z = (gate >> (2*(z ^ e)+(b ^ f))) & 1
    answers.append(z)
    pins.append((PERIOD*k, 142+14456*k, 18))
    mode, observed = sample(row, pins, backend, flips=changes)
    if (walk(HEADER, 2) ^ HEADER).bit_length() != 15 or (
            walk(HEADER, 16) ^ HEADER).bit_length() != 11 or (
            walk(HEADER, 512) ^ HEADER) != 1:
        raise AssertionError("wrong Queue calibration")
    for i, (_, b) in enumerate(cards):
        s, x, y = observed[3*i:3*i+3]
        if int(s) != answers[i]:
            raise AssertionError(("wrong selector", i, s))
        if x != expected(2*int(s)+16*b) or int(x[13]) == int(s):
            raise AssertionError(("wrong initial Queue band", i, x))
        if not (edit and edit[0] == i and edit[1]) and y != expected(3+16*b):
            raise AssertionError(("wrong second Queue band", i, y))
        if int(y[9]) != b:
            raise AssertionError(("wrong second tap", i, y))
    if int(observed[-1][::-1], 2) != 9937+(z << 17):
        raise AssertionError(("wrong key", observed[-1], answers))
    lost = alarm = None
    if not short:
        d = 314+30580*k
        _, steps = sample(row, [(i, -2, 5) for i in range(d+23)], backend, flips=changes)
        y = "".join(w[4] for w in steps)
        test = clock_break(y)
        if y[:11] != "01111011111" or test != ((d, "1", "0") if z else None):
            raise AssertionError(("bad heartbeat", y[:11], test, z))
        lost = watch(y)
        alarm = next((i for i, w in enumerate(steps) if w[:4] == "0011"), None)
        if (lost, alarm) != ((d, d+1) if z else (None, None)):
            raise AssertionError(("wrong detector", lost, alarm))
    return Result(mode, len(row.data), "".join(map(str, answers)), tuple(dates),
                  tuple(changes), lost, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="initial bit followed by one fresh bit per card")
    parser.add_argument("--gates", help="one hex digit per card, default e for OR")
    parser.add_argument("--edit", type=int, nargs=3, metavar=("INDEX", "FIRST", "SECOND"))
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    word = binary(args.word)
    gates = args.gates if args.gates is not None else "e"*(len(word)-1)
    if not word or len(gates)+1 != len(word):
        parser.error("supply an initial bit and as many fresh bits as gates")
    cards = [(int(g, 16), int(b)) for g, b in zip(gates, word[1:])]
    print(replay(int(word[0]), cards, edit=args.edit, backend=args.backend, short=args.short))
