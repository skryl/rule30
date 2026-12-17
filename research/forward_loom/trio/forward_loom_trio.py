"""Read Track command bits with two stationary eight-visit instructions."""
from argparse import ArgumentParser
from functools import lru_cache

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.forward_loom.spindle_circuit.forward_loom_spindle_circuit import (ANCHOR, PERIOD, Row, SPATIAL, START,
                                          operation, pack_turn, packet, sample, step)
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SENSOR, VERTICAL

CODES = ((5, 25, 25, 1, 8, 3, 23, 4), (5, 1, 26, 6, 11, 6, 26, 13))
LABELS = (6, 5, 2, 0, 1, 3, 8, 7, 4)
TICKS = PERIOD * 8


@lru_cache(maxsize=18)
def visits(phase, bit):
    result = []
    for op in CODES[bit]:
        phase = step(op, phase)
        result.append(phase)
    return tuple(result)


def transition(i, bit):
    """Index 8 latches. Other indices encode residue plus four if armed."""
    if i == 8:
        return 8
    if not bit:
        return 4 * (i // 4) + (i + 1) % 4
    return i // 4 * 4 + 4 if i % 4 == 1 else 0


def first(bits):
    """The input is a bit per command. No phase or command index enters a gate."""
    phase = LABELS[2]
    for k, bit in enumerate(bits):
        if bit not in "01":
            raise ValueError("expected binary commands")
        phase = visits(phase, int(bit))[-1]
        if phase == 4:
            return k
    return None


def trial(payload, word, limit=1200):
    result = replay(payload, word, limit)
    high = set(result.highs)
    n = limit if result.empty is None else result.empty
    k = first("1" if i in high else "0" for i in range(n))
    expected = result.fired[0] if result.fired else None
    if k != expected:
        raise AssertionError((k, expected))
    return k, None if k is None else (k + 1) * TICKS + ANCHOR


@lru_cache(maxsize=2)
def west(bit, backend):
    x = pack_turn(*operation(0), "", backend)
    for op in reversed(CODES[bit]+(5,)):
        x = pack_turn(*operation(op), x, backend)
    return x


def cone(i, bit, *, edit=False, backend="auto"):
    """One raw command cone plus the next full alarm check."""
    if edit and i != 5:
        raise ValueError("the diagnostic starts from armed residue one")
    y = west(bit, backend)
    w = packet(LABELS[i])
    if edit:
        w = w[:7] + "1" + w[8:]
        if not w.startswith(packet(0)):
            raise AssertionError("wrong one-cell patch")
        i = 3
    phase = LABELS[i]
    path = (phase,) + visits(phase, bit)
    if path[-1] != LABELS[transition(i, bit)]:
        raise AssertionError("transition")
    visits_at = [(j * PERIOD, packet(a)) for j, a in enumerate(path)]
    probes = [(t + ANCHOR, START, len(SPATIAL)) for t, _ in visits_at]
    points = sorted(probes + [(t, 0, len(z)) for t, z in visits_at]
                    + [(TICKS + ANCHOR + j, SENSOR, 1) for j in range(len(VERTICAL))])
    name, output = sample(Row(y + w, -len(y)), points, backend)
    data = dict(zip(points, output))
    if any(data[t, 0, len(z)] != z for t, z in visits_at):
        raise AssertionError("intermediate register")
    alarms = [t for t, j, length in probes if data[t, j, length] == SPATIAL]
    expected = [t + ANCHOR for t, a in ((0, phase), (TICKS, path[-1])) if a == 4]
    vertical = "".join(data[TICKS + ANCHOR + j, SENSOR, 1] for j in range(len(VERTICAL)))
    if alarms != expected or (vertical == VERTICAL) != (path[-1] == 4):
        raise AssertionError("incorrect detector trace")
    return name, path, alarms


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="check all 18 physical branches")
    parser.add_argument("--raw", action="store_true", help="check the final high and its veto")
    args = parser.parse_args()
    for word in ("00000", "00100"):
        print(word, trial("00100", word))
    if args.all:
        for i in range(9):
            for bit in range(2):
                print(i, bit, cone(i, bit), flush=True)
    if args.all or args.raw:
        print("third high", cone(5, 1))
        print("site 7 raised", cone(5, 1, edit=True))
