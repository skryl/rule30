"""Read any test of three live bits without consuming the packet."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import re

from research.hidden_tile.holly.hidden_tile_holly import ENTRY, PHASES, SPIN, WIDTHS, commands, packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LAND, PERIOD
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PIN
from research.general.orbits.orbits import sample
from research.tag_relay.head.tag_relay_head import _expand
from research.tag_relay.stock.tag_relay_stock import assemble


@lru_cache(maxsize=1)
def _tables():
    folder = REPO_ROOT / "Rule30"
    route = (folder / "TagRelayLensRoute.lean").read_text()
    stage = (folder / "TagRelayLensRaw.lean").read_text()

    def numbers(s, name):
        field = s.split("def " + name + " ", 1)[1].split("[", 1)[1].split("]", 1)[0]
        return tuple(map(int, re.findall(r"[0-9]+", field)))

    def keys(name):
        field = route.split("def " + name + " ", 1)[1].split("]", 1)[0]
        return tuple(re.findall(r'"([012]+)"', field))

    reps = numbers(route, "choose")
    weights = numbers(route, "weight")
    pres, posts = keys("leadKeys"), keys("backKeys")
    pairs = tuple(zip(numbers(stage, "op"), numbers(stage, "unwind"), strict=True))
    if len(reps) != 768 or len(weights) != 30 or len(pairs) != 9:
        raise AssertionError("invalid command tables")
    return reps, tuple(zip(weights, pres, posts, strict=True)), pairs


@lru_cache(maxsize=256)
def turn(mask):
    """Include LAND. Bit i of mask specifies the reading for Holly label i."""
    if mask not in range(256):
        raise ValueError("expected a byte")
    reps, routes, pairs = _tables()
    c, a, b = reps[3*mask:3*mask+3]
    w, pre, post = routes[c]
    if w != mask.bit_count():
        raise AssertionError("wrong contact weight")
    return (LAND + (SPIN,)*378 + commands(ARRIVE[a], ARRIVE[b], False)
            + _expand(pre, 108) + (SPIN,)*10 + pairs[w] + (SPIN,)*6
            + _expand(post, 90) + commands(a, b, False))


def _evolve(x, ticks):
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def evaluate(mask, i, east=0):
    """Scalar replay of all 792 payload commands after the standard landing."""
    if i not in range(8):
        raise ValueError("expected a label in 0..7")
    commands_ = turn(mask)[len(LAND):]
    phase = ENTRY[ARRIVE[i]]
    x = PHASES[phase] | east << WIDTHS[phase]
    if len(commands_) != 792:
        raise AssertionError("incorrect duration")
    for j, q in enumerate(commands_):
        x = (x << 19) | q
        if j == 595:
            value = (_evolve(x, 11) >> 10) & 1
        x = _evolve(x, 13)
    phase = ENTRY[i]
    if (x ^ PHASES[phase]) % (1 << WIDTHS[phase]):
        raise AssertionError(("failed to restore packet", mask, i))
    return value


def replay(masks, i, *, backend="auto"):
    """Run one unbroken finite Rule 30 cone, including all round trips."""
    ms = tuple(masks)
    if not ms:
        raise ValueError("specify at least one test")
    row = assemble(tuple(map(turn, ms)), i, backend, full=False)
    points = []
    for k, _ in enumerate(ms):
        points.extend(((PERIOD*k, 0, 11), (PERIOD*k+ADMIT, PIN, 1)))
    points.append((PERIOD*len(ms), 0, 11))
    _, data = sample(row, points, backend)
    for k, cells in enumerate(data[::2]):
        if not cells.startswith(packet(i)):
            raise AssertionError(("changed label", k, cells))
    readings = "".join(data[1::2])
    if readings != "".join(str(m >> i & 1) for m in ms):
        raise AssertionError(("pin readings", readings))
    return readings


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("label", type=int)
    parser.add_argument("masks", type=lambda m: int(m, 0), nargs="+")
    args = parser.parse_args()
    print(replay(args.masks, args.label))
