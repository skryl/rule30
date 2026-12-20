"""Raw Track substitution, its next thinning and a stationary all-zero alarm.

The input is the selected word. All displayed slots are literal samples of
ordinary Rule 30. A separate cyclic-tag interpreter checks both complete
displays. The terminal comparison changes one generated live bit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.loom import seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.trit_latch.trit_latch import PATTERN, TRIT
from research.track.spool.switch import epoch, rules
from research.track.spool.track_spool import X

PADS = (44, 50, 55, 64, 98, 118, 132)


def pitch(payload):
    return 4*(len(payload)+1)+9


def program(payload, word):
    """All blocks have common width. Each uses one input bit and index parity."""
    rules(payload)
    commands = []
    for i, b in enumerate(binary(word)):
        phase = "01" if i % 2 else "10"
        commands.append(phase)
        values = payload if b == "1" else "0"
        for k in range(len(payload)+1):
            commands.append({"0": "0011", "1": "1100", "": "1111"}[values[k:k+1]])
        commands.append(phase[::-1])
        commands.append(("02010" if i % 2 else "00201") if b == "1" else "00000")
    return "".join(commands)+"1201"


def install(payload, word, periods):
    cmd = program(payload, word)
    row = seed(cmd, periods)
    return Row(row.data[:-16]+TRIT.states[2], row.start), len(cmd)


def control(payload, m, j):
    """Probe the B in the preparation at entry j, after j symbols."""
    k = j*pitch(payload) + j % 2
    return 216*k+194, 23 + 110*(m-k-1)


def slots(payload, n, m):
    """Each slot is a pair of possible X records, accessed twice."""
    for i in range(n):
        for k in range(len(payload)+1):
            late = (62, 232) if (i+k) % 2 else (35, 273)
            for digit in (0, 1):
                c = i*pitch(payload)+2+4*k+2*digit
                j = 1+110*(m-c)-326
                yield digit, (216*c+9, j+9, 284), (216*c+late[0], j+late[0], late[1]+1)


def raw(data, key, digit):
    s = data[key]
    positions = [*PADS, len(s)-1]
    positions.insert(digit, positions.pop())
    block = "".join(s[i] for i in positions)
    assert block in ("00000000", X[digit])
    return "" if "1" not in block else block


def history(data, t, j):
    return "".join(data[r, j, 1] for r in range(t-2, t+1))


def passes(payload, word):
    """Use an odd-length source with exactly these selected odd positions."""
    table = rules(payload)
    tape = "".join(X[int(b)] for b in "0"+"".join(b+"0" for b in word))
    state = (tape, 4)
    for _ in range(2):
        state = epoch(table, *state)
    return state, epoch(table, *epoch(table, *state))


@dataclass(frozen=True)
class Report:
    backend: str
    commands: int
    substitution: tuple
    thinning: tuple
    live: str
    hits: tuple
    changed: tuple


def replay(payload, word, periods=3, backend="auto", *, early=None):
    """Optional early edit exchanges status while preserving the scanning phase."""
    row, m = install(payload, word, periods)
    n = len(word)
    clocks = list(slots(payload, n, m))
    terminal = 216*(m-4)+2
    date = 216*m+21
    final = (216*m-22, 23)
    end = date+17*periods
    windows = [(r, -6, 8) for r in range(end)]
    windows.append((terminal, 443, 12))
    windows.extend((r, final[1], 1) for r in range(final[0]-2, final[0]+1))
    for _, a, b in clocks:
        windows.extend((a, b))
        windows.extend((r, a[1]+283, 1) for r in range(a[0]-3, a[0]))
    cursors = [control(payload, m, k) for k in range(n)]
    for t, j in cursors:
        windows.extend((r, j, 1) for r in range(t-2, t+1))
    windows.sort()

    def trace(edit=None):
        name, results = sample(row, windows, backend, flip=edit)
        data = dict(zip(windows, results))
        hits = tuple(r for r in range(end) if data[r, -6, 8] == PATTERN)
        flags = data[terminal, 443, 12]
        first = "".join(raw(data, a, d) for d, a, _ in clocks), 4*int(flags[3])
        second = "".join(raw(data, b, d) for d, _, b in clocks), 4*int(flags[7+n % 2])
        assert (first, second) == passes(payload, word)
        for _, a, _ in clocks:
            assert history(data, a[0]-1, a[1]+283) == "000"
        return name, data, hits, first, second

    name, data, hits, first, second = trace()
    expected = tuple(range(date, end, 17))
    assert hits == (expected if "1" not in word else ())
    assert data[terminal, 443, 12][2] == str(int("1" not in word))
    live = history(data, *final)
    assert live == "00"+str(int("1" in word))
    if early is None:
        _, _, changed, _, _ = trace(final)
        assert changed == (() if hits else expected)
    else:
        if not 0 <= early < n or "1" in word[:early]:
            raise ValueError("choose a position with an all-zero prefix")
        assert history(data, *cursors[early]) == "000"
        _, other, changed, _, _ = trace(cursors[early])
        assert changed == () and history(other, *final) == "001"
    return Report(name, m, first, second, live, hits, changed)


def causality(payload, word, backend="auto"):
    """Change each fresh X high or vacancy individually at age nine.

    This local test follows the affected packet only. The later register
    need not remain intact after an intervention on a packet's X mark.
    """
    row, m = install(payload, word, 1)
    passed = suppressed = 0
    parity = 0
    for r, (d, a, b) in enumerate(slots(payload, len(word), m)):
        i, k = divmod(r // 2, len(payload)+1)
        stamp = a[0], a[1]+283
        _, baseline = sample(row, [a, b], backend)
        _, edited = sample(row, [a, b], backend, flip=stamp)
        assert baseline[0] == edited[0]
        selected = (parity+k) % 2 == 0
        assert bool(raw({a: baseline[0]}, a, d)) == (
            (payload if word[i] == "1" else "0")[k:k+1] == str(d))
        ordinary = raw({b: baseline[1]}, b, d)
        other = raw({b: edited[1]}, b, d)
        assert (ordinary != other) == selected
        passed += selected
        suppressed += not selected
        if k == len(payload) and d:
            parity ^= word[i] == "0"
    return passed, suppressed


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload")
    parser.add_argument("word", help="selected binary symbols")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--periods", type=int, default=3)
    parser.add_argument("--early", type=int)
    parser.add_argument("--marks", action="store_true")
    args = parser.parse_args()
    r = replay(args.payload, args.word, args.periods, args.backend, early=args.early)
    print(r.backend, r.commands, "packets")
    print("Substitution", *r.substitution)
    print("Next thinning", *r.thinning)
    print("Live site 23", r.live, "pulses", r.hits, "after comparison", r.changed)
    if args.marks:
        print("Causal marks and blocked marks", *causality(args.payload, args.word, args.backend))
