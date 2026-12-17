"""Isolated write interventions on the stationary ε, ε, 011 Apex tag register."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import SHORT, SITE, START, detect
from research.tag_relay_apex.tag.tag_relay_apex_tag import (
    DATA, MESSAGE, MESSAGES, OCCUPIED, PERIOD, WORDS, board, controls, issue,
    observed, step,
)
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

LAP = 3*PERIOD
DATE = 2*PERIOD + MESSAGE[0]
LATCH = 168
SELECT = 177
PRINT = (9, 9, 10, 9, 4, 5, 4, 10, 3, 6, 5, 15, 10, 10, 9, 10)


def certificate(i, site):
    """Recompute the six-bit endpoint route for a physical message edit."""
    if i not in range(16) or site not in (LATCH, SELECT):
        raise ValueError("unknown print label or edit site")
    if site == LATCH and i not in (5, 8):
        raise ValueError("the latch uses only the empty and one-bit inputs")
    patch, pairs = controls(True)
    packed = MESSAGES[i] ^ (1 << (site-MESSAGE[1]))
    state = int(patch[::-1], 2) | (packed << len(patch))
    width, mask, path = len(patch) + 38, (1 << 64)-1, 0
    for t, pair in enumerate(pairs):
        if width < 2 or state & 3 != pair:
            raise AssertionError(("western clock changed", i, site, t))
        keep, mask = advance(mask, state >> (width-2) & 3)
        width += keep-2
        path |= (keep + 8*mask) << (67*t)
        state ^= (state >> 1) | (state >> 2)
    result = next((j for j in range(16) if width >= WIDTHS[j]
                   and not (state ^ PHASES[j]) & ((1 << WIDTHS[j])-1)), None)
    if result is None:
        raise AssertionError(("no return", i, site))
    return (result+8) % 16, path


@dataclass(frozen=True)
class Report:
    backend: str
    words: tuple
    generated: tuple
    hits: tuple
    column: str


def replay(i, laps=2, edits=(), *, right="101", left="01", backend="auto"):
    """Sample one finite physical prefix. Edits are (lap index, site) pairs.

    A single extra command supplies the continuation for every rolling
    detector window whose start lies in the requested laps.
    """
    edits = tuple(edits)
    if laps < 1 or any(not 0 <= m < laps or j not in (LATCH, SELECT) for m, j in edits):
        raise ValueError("invalid lap count or edit")
    if len(dict(edits)) != len(edits):
        raise ValueError("use at most one site per lap")
    changes = dict(edits)
    steps = 3*laps
    future = "10101011001001"
    row = board(i, steps+1, future, left=left, right=right, backend=backend)
    times = [(PERIOD*k+t, j, 1) for k in range(steps) for t, j in OCCUPIED+DATA]
    times.extend((PERIOD*k+MESSAGE[0], MESSAGE[1], 38) for k in range(steps))
    expected_west = issue(steps, future, backend)
    end = laps*LAP
    times.extend(((end, -len(expected_west), len(expected_west)), (end, 0, max(WIDTHS))))
    # Insert the sparse readings into a chronological scan of the full sensor.
    times.sort()
    windows = []
    index = {}
    column_indices = []
    k = 0
    for t in range(end+SHORT[-1]):
        while k < len(times) and times[k][0] == t:
            index[times[k]] = len(windows)
            windows.append(times[k])
            k += 1
        column_indices.append(len(windows))
        windows.append((t, SITE, 1))
    flips = [(LAP*m+DATE, j) for m, j in edits]
    engine, raw = sample(row, windows, backend, flips=flips)
    column = "".join(raw[p] for p in column_indices)
    path, generated = [], []
    for k in range(steps):
        w = observed([raw[index[(PERIOD*k+t, j, 1)]] for t, j in OCCUPIED+DATA])
        msg = raw[index[(PERIOD*k+MESSAGE[0], MESSAGE[1], 38)]]
        if msg != word(MESSAGES[WORDS.index(w)], 38):
            raise AssertionError(("unexpected message", k))
        if k % 3 == 2:
            generated.append((int(msg[LATCH-MESSAGE[1]]), int(msg[SELECT-MESSAGE[1]])))
        path.append(w)
    if raw[index[(end, -len(expected_west), len(expected_west))]] != expected_west:
        raise AssertionError("the western continuation changed")
    packet = raw[index[(end, 0, max(WIDTHS))]]
    labels = [j for j in range(16) if packet.startswith(word(PHASES[j], WIDTHS[j]))]
    if len(labels) != 1:
        raise AssertionError(("end packet", labels))
    path.append(WORDS[labels[0]])
    if path[0] != WORDS[i]:
        raise AssertionError(("start", path[0]))
    for k, w in enumerate(path[:-1]):
        nxt = step(w, k)
        if k % 3 == 2 and k//3 in changes:
            site = changes[k//3]
            if site == LATCH:
                if w not in ("", "1"):
                    raise ValueError("site 168 requires a latch input")
                nxt = "" if w else "011"
            elif w == "11011":
                nxt = w[1:]
        if path[k+1] != nxt:
            raise AssertionError(("tag step", k, w, path[k+1], nxt))
    hits = detect(column, wide=False)
    wanted = tuple(PERIOD*k+START for k, w in enumerate(path[:-1]) if not w)
    if hits != wanted or hits != detect(column, wide=False, dense=True):
        raise AssertionError(("stationary beacon", hits, wanted))
    return Report(engine, tuple(path), tuple(generated), hits, column)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--laps", type=int, default=2)
    args.add_argument("--edit", type=int, default=0)
    options = args.parse_args()
    for initial, site in ((3, LATCH), (5, LATCH), (10, SELECT)):
        report = replay(initial, options.laps, ((options.edit, site),))
        print(f"Edit at ({options.edit*LAP+DATE}, {site})")
        print(" → ".join(v or "ε" for v in report.words))
        print("Generated pairs", report.generated)
        print("Detector starts", report.hits)
