"""Find and replay the first-change timing certificates on the Flare medium."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import cache
from pathlib import Path
import re

from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Row

ROOT = REPO_ROOT
BACKGROUND = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7


def bit(phase):
    return (BACKGROUND >> (phase % 143)) & 1


def packed(value, width):
    return "".join(str(value >> j & 1) for j in range(width))


@cache
def flight():
    """Use the same 26 certified sets of wave prefixes as the Lean proof."""
    path = ROOT / "Rule30/CompassQueueFlareWave.lean"
    section = path.read_text().split("def flight :")[1].split("def phase")[0]
    masks = tuple(int(hex_word, 16) for hex_word in re.findall(r"=> (0x[0-9a-f]+)", section))
    assert len(masks) == 26
    return masks


def step(word):
    """Packed Rule 30 on the inner sites, dropping the left edge."""
    return word ^ ((word >> 1) | (word >> 2))


def advance(phase, states):
    """Propagate a five-cell prefix with both possible eastern extensions."""
    left = bit(phase-1)
    retreat = not left and any(w % 2 != bit(phase) for w in states)
    known = bit(phase-2) + 2*left
    result = {(step(known + 4*w + 128*east) >> (not retreat)) & 31
              for w in states for east in (0, 1)}
    return retreat, result


@cache
def route(phase):
    """Return the time correction, wave phase and sequence of certified masks."""
    states = set(range(1-bit(phase), 32, 2))
    moves = []
    west = 0
    for ticks in range(19):
        q = (phase + 39*ticks - west) % 143
        for t, mask in enumerate(flight()):
            if q == (47 + 39*t - t//2) % 143 and all(mask >> w & 1 for w in states):
                if moves:
                    moves[-1] = (moves[-1][0], mask)
                return ticks - 2*west - t % 2, t, tuple(moves)
        retreat, states = advance(q, states)
        moves.append((retreat, sum(1 << w for w in states)))
        west += retreat
    return None


def contacts(phase, word):
    """Move the west edge left every tick. The initial 44 bits suffice forever."""
    for ticks in range(55):
        q = (phase + 38*ticks) % 143
        offset = (47-q) % 143
        if offset <= 39:
            prefix = sum(bit(q+j) << j for j in range(offset))
            if word % (1 << offset) == prefix:
                yield (ticks, offset), (word >> offset) & 31
        word = step(bit(q-2) + 2*bit(q-1) + 4*word) % (1 << 44)


@cache
def witness(phase):
    """Look for a single-bit switch between a wave and a waiting station."""
    windows = {w: dict(contacts(phase, w)) for w in range(1-bit(phase), 64, 2)}
    candidates = []
    for w, cells in windows.items():
        for key, value in cells.items():
            if flight()[0] >> value & 1 and windows[w ^ 2].get(key, 0) % 16 == 8:
                candidates.append((*key, w))
    ticks, offset, word = min(candidates)
    return word, ticks, offset

def certificates():
    """Rebuild the two Lean tables without reading the solutions."""
    paths, examples = [], []
    for phase in range(143):
        path = route(phase)
        if path is not None:
            z, t, moves = path
            masks = ",".join(f"({str(d).lower()},0x{s:x})" for d, s in moves)
            paths.append(f"  | {phase} => some ({z},{t},[{masks}])")
        else:
            w, r, n = witness(phase)
            examples.append(f"  | {phase} => ({w},{r},{n})")
    return paths, examples


def installs(site, tail="0"):
    """Yield each row with its promised first 00 end tick or its lower bound."""
    if site < 13:
        raise ValueError("the Flare contact occupies 9 through 12")
    phase = (38 + site) % 143
    west = "".join(str(bit(phase-j-1)) for j in range(143))
    path = route(phase)
    if path is not None:
        yield Row(str(1-bit(phase)), site, west, tail), 2*site + path[0] - 1, True
    else:
        w, ticks, offset = witness(phase)
        end = ticks + 2*(site-ticks+offset) - 1
        yield Row(packed(w, 44), site, west, tail), end, True
        yield Row(packed(w ^ 2, 44), site, west, tail), end+11, False


def replay(site, tail="0", backend="auto"):
    for row, tick, exact in installs(site, tail):
        limit = tick if exact else tick-1
        name, hit = first(row, "00", limit, backend, site=2, vertical=True)
        if hit != (tick if exact else None):
            raise AssertionError((site, tick, hit))
        yield name, row.data[:6], tick, exact


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("site", nargs="?", type=int, default=597)
    parser.add_argument("--tail", default="0", help="repeating eastern word")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    if args.certificates:
        for table in certificates():
            print(*table, sep="\n")
    else:
        p = (38+args.site) % 143
        print(f"First change at {args.site}, phase {p} of 143")
        for mode, digits, tick, exact in replay(args.site, args.tail, args.backend):
            verdict = f"first 00 ends at {tick}" if exact else f"no 00 through {tick-1}"
            print(f"{mode}  bits {digits}  site 2  {verdict}")
