"""A sender change and an independent rear-slot change on the same Bobbin installation."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, pop, scan
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.bobbin.tag_relay_apex_bobbin import MESSAGE, PERIOD, STATES, tape
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES

DOMAIN = dict(STATES)
DOMAIN.update({
    2: State(4, (3, 2, 3)), 9: State(1, (0,)), 10: State(0, (3, 0)),
    13: State(4, (3, 2, 1)), 15: State(4, (3, 2, 2)),
})
LABEL = {v: i for i, v in DOMAIN.items()}
TAPS = (0, 2, 24, 29, 31)
CODES = {20: 3, 6: 11, 4: 14, 18: 6, 0: 7, 5: 5, 7: 1, 24: 0, 10: 4,
         21: 8, 29: 2, 1: 9, 8: 10, 31: 13, 28: 15}
SEEDS = ("00001", "00010001000010")


def parse(msg):
    key = sum((msg >> j & 1) << k for k, j in enumerate(TAPS))
    return DOMAIN[CODES[key]]


@dataclass(frozen=True)
class Report:
    labels: tuple
    before: tuple
    after: tuple
    flags: tuple
    hits: tuple


def replay(seed=SEEDS[0], *, first=False, second=False, steps=6, right="0", backend="auto"):
    initial = scan(0, seed)
    if initial not in LABEL or steps < 2:
        raise ValueError("expected a supported initial FIFO and at least two visits")
    i = LABEL[initial]
    if (first or second) and i not in (3, 15):
        raise ValueError("diagnostic requires initial FIFO 4 or 322")

    # Coordinates and interventions are set before any observation.
    edits = {}
    if first:
        edits[0] = 7 if i == 3 else 0
    if second:
        edits[1] = 0
    future = "011010"
    lower = tape(steps+1, future, backend)
    row = Row(lower + word(PHASES[i], WIDTHS[i]), -len(lower), right=right)
    end = PERIOD*steps+3285
    z = int(cone(row, row.start, end+216)[::-1], 2)
    column = bytearray(end)
    messages, boundary = [], []
    for t in range(end):
        n, s = divmod(t, PERIOD)
        origin = -row.start-t
        if s == 0:
            boundary.append(z >> origin & ((1 << max(WIDTHS))-1))
            if n == steps:
                west = tape(1, future, backend)
                if origin != len(west) or z & ((1 << origin)-1) != int(west[::-1], 2):
                    raise AssertionError("western continuation changed")
        if s == MESSAGE[0]:
            j = origin+MESSAGE[1]
            u = z >> j & ((1 << 38)-1)
            if n in edits:
                z ^= 1 << (j+edits[n])
            messages.append((u, z >> j & ((1 << 38)-1)))
        column[t] = 48 + (z >> (origin-884) & 1)
        z ^= (z >> 1) | (z >> 2)

    # Compare the raw observations only after the last update.
    state = initial
    raw, date = seed, 0
    labels, before, after, flags, hits = [], [], [], [], []
    for n, (u, v) in enumerate(messages):
        j = LABEL[state]
        labels.append(j)
        if u != MESSAGES[j] or boundary[n] & ((1 << WIDTHS[j])-1) != PHASES[j]:
            raise AssertionError(("wrong controller state", n, j))
        before.append(parse(u))
        after.append(parse(v))
        flags.append((u >> 7 & 1, u & 1, u >> 22 & 1))
        if before[-1] != state:
            raise AssertionError(("wrong five taps", n))
        if date is not None and scan(date, raw) != state:
            raise AssertionError(("wrong source", n, raw, state))
        if not state.ones:
            hits.append(PERIOD*n+2109)
        if n in edits:
            date = None
            if u ^ v != 1 << edits[n]:
                raise AssertionError("more than one changed cell")
            if n == 0:
                # 4 keeps its visible input but prints 22. The other
                # sender's last 2 is replaced by 3 before its first pop.
                if after[-1] != DOMAIN[3 if i == 3 else 2]:
                    raise AssertionError("first intervention")
                state = DOMAIN[1 if i == 3 else 11]
                continue
            if j not in (1, 11) or after[-1] != DOMAIN[12-j]:
                raise AssertionError("rear-slot intervention")
        elif after[-1] != state:
            raise AssertionError("unexpected change")
        if date is not None and state.ones:
            k = raw.index("1")
            raw = raw[k+1:] + TABLE[(date+k) % 5]
            date += k+1
        state = pop(after[-1]) if after[-1].ones else after[-1]
    j = LABEL[state]
    if boundary[-1] & ((1 << WIDTHS[j])-1) != PHASES[j]:
        raise AssertionError("wrong final landing")
    column = column.decode("ascii")
    for dense in (False, True):
        found = detect(column, wide=False, dense=dense)
        if found != tuple(hits):
            raise AssertionError(("unexpected report", dense, found, hits))
    return Report(tuple(labels), tuple(before), tuple(after), tuple(flags), tuple(hits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", default=SEEDS[0])
    parser.add_argument("--first", action="store_true")
    parser.add_argument("--second", action="store_true")
    parser.add_argument("--all", action="store_true", help="both senders and all edit choices")
    args = parser.parse_args()
    cases = product(SEEDS, (False, True), (False, True)) if args.all else [
        (args.seed, args.first, args.second)]
    for seed, first, second in cases:
        result = replay(seed, first=first, second=second)
        visits = ["".join(map(str, s.ones)) or "-" for s in result.before]
        print(seed, int(first), int(second), " → ".join(visits), result.hits)
