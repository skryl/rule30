"""Two nested post-substitution scans of the eight cyclic-tag rules.

Sample the return, five ticks earlier and six ticks earlier. A literal
cyclic tag interpreter independently checks every observed bit. Exact
repetition of the neutral panel is compressed after checking the carry.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.track.spool.second import start, transfer
from research.track.spool.switch import X, capacity, epoch, layout, rules, script, slot


def bits(s):
    return tuple(map(int, s))


def token(b):
    return bits(f"001100011000001111110{b}1100110000000011")


LEAD = bits("10100110"), bits("00100001")
BACK = bits("00110110000001110110001101100000110011")
ADJUST = {
    (0, 0): token(1),
    (1, 0): bits("00000110000000110001101111100000110011"),
    (0, 1): bits("00110001100011101101100000000110000011"),
    (1, 1): bits("00000000110000000011001101100000110011"),
}
TERMINAL = token(1) + (1, 1, 1)
TILE = tuple((token(b) + token(1-b))*4 for b in (0, 1))
EAST = start()[:6]


def radius(payload):
    return 8*(len(payload)+1)*capacity(payload)


def walk(payload, p, q, w):
    active = w[q::2]
    return "".join(payload if b == "1" else "0" for b in active) if p else active


@lru_cache(None)
def tail(payload, p, active, b):
    """A single local literal and a correction chosen by the program."""
    if not active:
        return token(b) + (token(1) if b else BACK)
    if not b:
        return token(0) + token(1)
    changes = tuple(len(walk(payload, p, a, payload)) % 2 for a in (0, 1))
    return token(1) + ADJUST[changes]


@dataclass(frozen=True)
class Lane:
    literal: tuple
    first: tuple
    second: tuple


@lru_cache(None)
def neutral(s, b):
    r, data = transfer(s, TILE[b])
    if s != r:
        raise AssertionError("Panel failed to restore its entering carry")
    return data


@lru_cache(None)
def lane(state, b):
    top = TILE[b]
    middle = neutral(state[:5], b)
    last = neutral(state, b)
    # A false record draws its sole high at position 2, panel 2.
    # The following singleton draws its high on panel 3*2+2.
    return Lane(
        ((top[59], top[38]), (top[21], top[0])),
        ((middle[24], middle[7]), (middle[33], middle[7]), (middle[109], middle[83])),
        tuple((last[76*((3+c-q) % 4)+(35 if c else 29)], last[18])
              for q in range(4) for c in range(2)),
    )


@lru_cache(None)
def cross(state, w):
    return transfer(state, w)


def header(word):
    h, t, letters, locations = layout(word)
    # This board uses an eight-cell lead to set the phase.
    return h, t, tuple(map(int, letters[1:])), tuple(j-1 for j in locations)


def panel_rows(payload, p, m, letters):
    state, _ = cross(EAST, LEAD[p])
    rows = []
    for j, b in enumerate(letters):
        rows.append(lane(state, b))
        state, _ = cross(state, tail(payload, p, j < m, b))
    _, fifth = cross(state[:5], TERMINAL)
    _, sixth = cross(state, TERMINAL)
    if fifth[6] != sixth[40]:
        raise AssertionError("The two physical copies of the first cursor disagree")
    return rows, fifth[6], sixth[12]


def observe(payload, h, t, locations, panel, i):
    table = rules(payload)
    rows, f, g = panel
    k, y = divmod(i, 2)
    p, m = t % 2, (t+1)//2
    if k <= h+2:
        if k == h+2:
            phase, indices, choices = p, range(m), ("0", payload)
        else:
            phase, indices = int(k == h+1), locations[::1 << k]
            choices = ("0", "1")
        marks = (rows[j].literal for j in indices)
    elif k == h+3:
        phase = f
        choices = ("0", walk(payload, p, 0, payload), walk(payload, p, 1, payload))
        marks = (row.first for row in rows[:m])
    else:
        phase = g
        choices = []
        for q in range(4):
            for b in ("0", payload):
                first = walk(payload, p, q % 2, b)
                choices.append(walk(payload, f, f ^ (q % 2) ^ (q >> 1), first))
        marks = (row.second for row in rows[:m])
    masks = [script(table, phase, y, s) for s in choices]
    text = "".join(slot(mask, *m) for group in marks for mask, m in zip(masks, group))
    return text, 4*phase


def replay(payload, word):
    table = rules(payload)
    h, t, letters, locations = header(word)
    panels = panel_rows(payload, t % 2, (t+1)//2, letters)
    expected = "".join(X[int(b)] for b in word), 0
    width = 49+(304*radius(payload)+76)*len(letters)
    for i in range(2*h+10):
        actual = observe(payload, h, t, locations, panels, i) if word else ("", 0)
        if actual != expected:
            raise AssertionError((payload, word, i, expected, actual))
        offset = 0 if i <= 2*h+5 or not word else 5 if i <= 2*h+7 else 6
        yield i, width+i if word else i, offset, actual
        expected = epoch(table, *expected)


def edit_cursor(payload, word, j, second):
    """Change one Y high in a diagnostic run. Transfer the actual edited prefix."""
    rules(payload)
    h, t, letters, _ = header(word)
    m, p = (t+1)//2, t % 2
    if not 0 <= j < m:
        raise ValueError("Index outside selected literals")
    before, state = (EAST[:5], EAST[5:]) if second else ((), EAST[:5])
    tile_no, offset = (8, 24) if second else (2, 59)
    before, lead = cross(before, LEAD[p])
    state, _ = cross(state, lead)
    for k, b in enumerate(letters):
        tile = neutral(before, b)
        if k == j:
            # The other copies of this tile transmit without change.
            checked = cross(state, tile)[0]
            if checked != state:
                raise AssertionError("Non-neutral pre-edit panel")
            if not tile[offset]:
                raise ValueError("No high in the selected singleton slot")
            edited = tile[:offset] + (0,) + tile[offset+1:]
            state, _ = cross(state, edited)
        # Once neutral, all remaining identical copies can be skipped.
        remaining = radius(payload) - (tile_no+1 if k == j else 0)
        for _ in range(remaining):
            next_state, _ = cross(state, tile)
            if next_state == state:
                break
            state = next_state
        before, block = cross(before, tail(payload, p, k < m, b))
        state, _ = cross(state, block)
    _, foot = cross(before, TERMINAL)
    _, result = cross(state, foot)
    return result[12 if second else 6]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", help="nonempty even-length binary payload")
    parser.add_argument("word", help="literal binary input")
    parser.add_argument("--cuts", action="store_true", help="delete each generated singleton high")
    args = parser.parse_args()
    try:
        traces = list(replay(args.payload, args.word))
    except ValueError as error:
        parser.error(str(error))
    h, t, letters, _ = header(args.word)
    print(f"h={h}  t={t}  selected={letters[:(t+1)//2]}")
    for i, exponent, offset, (tape, phase) in traces:
        print(f"pass {i:2}   tick 30*2^{exponent}-{offset}   phase {phase}   {len(tape)} bits")
    if args.cuts:
        rows, f, g = panel_rows(args.payload, t % 2, (t+1)//2, letters)
        for j, row in enumerate(rows[:(t+1)//2]):
            for second, high, cursor in ((False, row.literal[0][0], f), (True, row.first[0][0], g)):
                if high:
                    edited = edit_cursor(args.payload, args.word, j, second)
                    if edited == cursor:
                        raise AssertionError("Cursor did not flip")
                    print(f"cut pass {2*h+5+2*second}, selected lane {j}, next phase {4*cursor} -> {4*edited}")


if __name__ == "__main__":
    main()
