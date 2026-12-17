"""Replay the periodic nine-state recycling register under Rule 30."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, SENSOR, SPATIAL, START, VERTICAL
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, OPS, PERIOD,
                                            advance, pack_turn, packet)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

P, X, Y, B, W, Z = "10000", "01000", "00100", "00010", "00001", "00110"
TABLE = P, Y, X, "0", Z
PHASE = dict(zip("xywzfghde", (6, 3, 5, 0, 2, 8, 7, 1, 4)))
EXTRA = {16: ((0, 2), (0,), False), 23: ((0, 0, 0), (0,), True)}
WAIT = 5, 1, 2, 23, 0, 0, 1
WRAP = 5, 4, 3, 6, 6, 0, 4
DRAIN = 5, 2, 3, 0, 3, 23, 16
STRIDE = 7*PERIOD


def span(d):
    if d < 0:
        raise ValueError("expected a nonnegative size")
    return 5*d+9


def halt(d):
    return 5*span(d)+d+1


def order(d, k):
    j = k % span(d)
    return WRAP if j == span(d)-1 else DRAIN if j == d else WAIT


def split(op):
    if op in EXTRA:
        return EXTRA[op]
    return *OPS[op], op == 8


@lru_cache(maxsize=1)
def panel(d, blocks, backend):
    y = pack_turn(*split(0), "", backend)
    for k in reversed(range(blocks)):
        for op in reversed(order(d, k)):
            y = pack_turn(*split(op), y, backend)
    return y


READ = ((0, 303, -63), (3, 257, 277), (12, -63, 104), (17, 148, 318), (21, -64, 136))
ENABLE = ((1, 130, -63), (5, 351, 317), (14, -62, 9), (19, 214, 225), (24, -64, 247))
WRITE = (
    (2, (387, -63, -60, -57, -56), (-64, -63, -60, -57, -56)),
    (8, (-64, -62, 179, -60, -59), (-64, -62, 269, -60, -59)),
    (16, (-63, -61, -60, -58, -55), (-63, 43, -61, -60, -58)),
    (20, (-64, -63, -61, -57, -55), (-64, -63, -61, -57, -55)),
    (28, (-64, -62, -60, -59, -58), (-64, -62, 29, 57, -60)),
)


def mode(d, k, start, edit):
    cycles, age = divmod(k, span(d))
    if start == "x" and (edit is None or k < edit):
        return "xy"[cycles % 2]
    if edit is not None:
        cycles -= edit//span(d)-1
    if cycles < 5:
        return "wzfgh"[cycles]
    return "d" if cycles == 5 and age <= d else "e"


@dataclass(frozen=True)
class Reference:
    phases: tuple
    heads: tuple
    writes: tuple
    alarms: tuple
    left: str


def reference(d, start, blocks, edit=None):
    """Literal cyclic tag steps, including a possible one-bit queue change.

    Supply edit as a zero-based block number after the generation of Y
    and through its return to the front in any live Y pass.
    """
    if start not in ("x", "w") or blocks < 1:
        raise ValueError("choose x or w and at least one block")
    n = span(d)-1
    if edit is not None and (start != "x" or edit not in range(blocks)
                             or edit//span(d) % 2 != 1):
        raise ValueError("edit requires a covered block of a generated Y pass")
    w = P*n+(X if start == "x" else W)
    phase = PHASE[start]
    phases, heads, writes, alarms = [], [], [], []
    for k in range(blocks):
        if k == edit:
            j = 5*(n-k % span(d))+3
            assert w[j-3:j+2] == Y and phase == PHASE["y"]
            w = w[:j]+"1"+w[j+1:]
            phase = PHASE["z"]
        if phase != PHASE[mode(d, k, start, edit)]:
            raise AssertionError((k, phase))
        if not w:
            alarms.append(k*STRIDE+ANCHOR)
        assert (phase == PHASE["e"]) == (not w)
        for rule in TABLE:
            heads.append(w[:1] or "0")
            writes.append(rule if w.startswith("1") else "")
            w = w[1:]+writes[-1]
        for op in order(d, k):
            phases.append(phase)
            pre, post, alternate = split(op)
            phase = advance(post, (ALTERNATE if alternate else ARRIVE)[advance(pre, phase)])
    return Reference(tuple(phases+[phase]), tuple(heads), tuple(writes), tuple(alarms), w)


def targets(d, ref, blocks):
    for j, i in enumerate(ref.phases):
        yield j*PERIOD, 0, packet(i)
    for k in range(blocks):
        t = k*STRIDE+ANCHOR
        col = 1+int(order(d, k) == WRAP)
        occupied = str(int(ref.phases[7*k] != PHASE["e"]))
        yield t+57, -529, occupied
        yield t+486, SENSOR, occupied
        for r in range(5):
            j = 5*k+r
            yield t+READ[r][0], -784+READ[r][col], ref.heads[j]
            yield t+ENABLE[r][0], -784+ENABLE[r][col], str(int(bool(ref.writes[j])))
            for x, b in zip(WRITE[r][col], ref.writes[j].ljust(5, "0")):
                yield t+WRITE[r][0], -784+x, b


@dataclass(frozen=True)
class Orbit:
    backend: str
    ticks: int
    alarms: tuple
    checks: int


@lru_cache(maxsize=1)
def loaded_panel(d, blocks, backend):
    y = panel(d, blocks, backend)
    for _ in range(2):
        y = pack_turn(*split(0), y, backend)
    return y


def seed(start):
    data = packet(6)
    return data if start == "x" else data[:5]+"0"+data[6:]


def replay(d=0, start="w", blocks=None, edit=None, *, load=False, backend="auto"):
    """Check one light cone at all specified contacts and every detector anchor."""
    if blocks is None:
        blocks = halt(d)+1
    ref = reference(d, start, blocks, edit)
    y = (loaded_panel if load else panel)(d, blocks, backend)
    offset = 2*PERIOD if load else 0
    x = Row(y+(seed(start) if load else packet(PHASE[start])), -len(y))
    flip = None if edit is None else (offset+edit*STRIDE, 7)
    checks = [(offset+t, j, s) for t, j, s in targets(d, ref, blocks)]
    if load:
        checks.append((0, 0, seed(start)))
    spatial = [(j*PERIOD+ANCHOR, START, len(SPATIAL)) for j in range(7*blocks+2*load)]
    probes = [offset+k*STRIDE+ANCHOR for k in range(blocks)]
    points = [(t, j, len(s)) for t, j, s in checks]+spatial
    points.extend((t+u, SENSOR, 1) for t in probes for u in range(len(VERTICAL)))
    points = sorted(set(points))
    actual, data = sample(x, points, backend, flip=flip)
    windows = dict(zip(points, data))
    for t, j, expected in checks:
        raw = windows[t, j, len(expected)]
        if (t, j) == flip:
            raise AssertionError("unexpected simultaneous diagnostic contact")
        if flip and t == flip[0] and not j:
            assert raw[:8] == packet(PHASE["y"])[:8]
            raw = raw[:7]+"1"+raw[8:]
        if raw != expected:
            raise AssertionError((t, j, raw, expected))
    seen = tuple(p[0] for p in spatial if windows[p] == SPATIAL)
    expected = tuple(offset+t for t in ref.alarms)
    if seen != expected:
        raise AssertionError((seen, expected))
    calm = VERTICAL[:486]+"1"+VERTICAL[487:]
    for t in probes:
        word = "".join(windows[t+u, SENSOR, 1] for u in range(len(VERTICAL)))
        if word != (VERTICAL if t in seen else calm):
            raise AssertionError(("incorrect vertical probe", t))
    return Orbit(actual, offset+blocks*STRIDE, seen, len(points))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("start", choices=("x", "w"))
    parser.add_argument("--size", type=int, default=0)
    parser.add_argument("--blocks", type=int)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--load", action="store_true", help="two quiet startup commands")
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    try:
        n = args.blocks if args.blocks is not None else halt(args.size)+1
        r = reference(args.size, args.start, n, args.edit)
        print("packets", n, "commands", n*5, "alarms",
              tuple(t+2*PERIOD*args.load for t in r.alarms))
        print("remaining tape", r.left or "(empty)")
        if args.raw:
            print(replay(args.size, args.start, n, args.edit, load=args.load))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
