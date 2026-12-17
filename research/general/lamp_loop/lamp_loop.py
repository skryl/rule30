"""Replay the unedited Quick orbit and separate one- or two-cell comparisons."""
import argparse
from dataclasses import dataclass

from research.general.lamp_nand.lamp_nand import evolve, source
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


# Rows sampled from site -6 to site 12. The masks use the seven-bit
# address at 6..12, least significant site first.
CLOCKED = "00101010"
MASKS = (
    (0, 0x46474647464746474647464746474647),
    (0x10101010101010101010101010101010, 0x282828A8282828A8282828A8282828A8),
    (0x04040444040404440404044404040444, 0xA8E8E8AAA8E8E8AAA8E8E8AAE8E8E8A8),
)


def selector(x):
    """Argument x packs sites 1 onward of an instruction, site 1 low."""
    pair, address = x >> 2 & 3, x >> 5 & 127
    if pair == 3:
        raise ValueError("selector requires a high current NAND result")
    lo, hi = ((mask >> address) & 1 for mask in MASKS[pair])
    if lo and hi:
        raise ValueError("an address selects both command polarities")
    return 0 if lo else 1 if hi else None


def key(x):
    """Eastern XOR input at the capture row, with the same bit order."""
    a, b, c, d, e = (x >> j & 1 for j in range(3, 8))
    if not a:
        return 1
    return c & (d | e) if b else c ^ 1


def require(test, tick, reason):
    if not test:
        raise ValueError((tick, reason))


def packed(row):
    return int(row[7:][::-1], 2)


def sample(word, start, length, backend="auto", flips=()):
    """Flips are relative to start, applied after the specified row was sampled."""
    _, rows = orbits.sample(seed(word), ((t, -6, 19) for t in range(start, start+length)),
                            backend, flips=[(start+t, j) for t, j in flips])
    return rows


def clocked(row):
    return row.startswith(CLOCKED)


def alarm(row):
    return row[6:9] == "000"


def date(rows, t, gap):
    """Check every ordinary tick up to the next start."""
    require(clocked(rows[t]) and clocked(rows[t+gap]), t, "missing start")
    require(not any(clocked(r) for r in rows[t+1:t+gap]), t, "unexpected start")


@dataclass(frozen=True)
class Round:
    index: int
    result: int | None
    command: int | None
    selector: int | None
    transfer: int | None

    @property
    def short(self):
        return self.result == 1

    @property
    def hit(self):
        return self.short and self.command == self.selector


def cycles(events):
    """Round indices of consecutive short, short, long instructions."""
    return [a.index for a, b, c in zip(events, events[1:], events[2:])
            if a.short and b.short and c.result == 0]


def replay(word=3, rounds=240, backend="auto"):
    """Test every tick for the two stationary patterns, with no edits."""
    if rounds < 1:
        raise ValueError("expected at least one round")
    rows = sample(word, 0, 8*rounds+18, backend)
    x = word
    events = []
    for t, row in enumerate(rows):
        require(packed(row) == x & 4095 and int(row[6]) == int(t % 8 != 7),
                t, "physical prefix differs from the word evolution")
        if t % 8 == 0:
            active, value = bool(x & 1), source(x)
        require(alarm(row) == (t % 8 == 7 and value == 0), t, "alarm")
        require(clocked(row) == (t % 8 == 1 and active), t, "instruction")
        if t % 8 == 0 and t < 8*rounds:
            result = command = selected = None
            if active:
                v = packed(rows[t+1])
                result = int(v & 12 != 12)
                command = v >> 4 & 1
                require(v & 3 == 0 and command == ((x >> 3 & 1) ^ int(bool(x & 48))),
                        t, "generated command")
                require(rows[t+7][6:9] == f"00{result}" and
                        rows[t+8][7:9] == str(result)*2, t, "gate or register")
                date(rows, t+1, 8 if result else 16)
                if result:
                    selected = selector(v)
                    require(alarm(rows[t+15]) == (selected == command), t, "comparison")
                    date(rows, t+9, 16 if selected == command else 8)
            if value is not None:
                capture = packed(rows[t+4])
                written = int(rows[t+8][10])
                require(result == value == (capture >> 1 & 1), t, "capture")
                require(written == (value ^ key(capture)), t, "writeback")
                if not value:
                    require(int(rows[t+11][7]) == int(rows[t+13][7]) == written,
                            t, "long-branch recovery")
            events.append(Round(t//8, result, command, selected, value))
        x = evolve(t, x)
    return events


def transfer_test(word, index, backend="auto"):
    """Reverse the capture or the written data on distinct diagnostic copies."""
    if index < 0:
        raise ValueError("expected a nonnegative index")
    t = 8*index
    rows = sample(word, t, 18, backend)
    bit = source(packed(rows[0]))
    if bit is None:
        raise ValueError("expected a transfer")
    other = sample(word, t, 18, backend, [(4, 2)])
    require(other[7][6:9] == f"00{1-bit}" and other[8][7:9] == str(1-bit)*2 and
            other[8][10] != rows[8][10], t, "capture failed to reverse both writes")
    date(other, 1, 16 if bit else 8)
    flipped = sample(word, t, 18, backend, [(8, 4)])
    gap = 8 if bit else 16
    for data in rows, flipped:
        date(data, 1, gap)
    old, new = (data[1+gap][9:13] for data in (rows, flipped))
    require(old != new, t, "written data did not affect instruction field")
    if bit:
        require(old[2] != new[2], t, "unchanged command")
    else:
        require(flipped[11][7] == flipped[13][7] != rows[8][10], t, "bad recovery")
    return old, new


@dataclass(frozen=True)
class Trial:
    start: int
    command: int
    outcomes: tuple
    sensitive: tuple
    changed: tuple
    fields: tuple


def trial(word=3, index=0, backend="auto"):
    """One real triple and separate comparisons of its causal inputs."""
    if index < 0:
        raise ValueError("expected a nonnegative start")
    start = 8*index

    def observe(*edits):
        return sample(word, start, 34, backend, edits)

    rows = observe()
    if [t for t in range(24) if alarm(rows[t])] != [23]:
        raise ValueError("expected a short, short, long triple")
    for t, gap in ((1, 8), (9, 8), (17, 16)):
        date(rows, t, gap)
    command = int(rows[9][11])
    require(selector(packed(rows[9])) == command, start, "wrong selector")
    reversed_copy = observe((8, 1))
    require(reversed_copy[10:] == observe((9, 2))[10:], start, "register isolation")
    require(rows[16][7:12] == "11001" and reversed_copy[16][7:12] == "11010",
            start, "pair at sites four and five")
    outcomes = []
    for a in (0, 1):
        for b in (0, 1):
            edits = [(9, i) for i, bit in ((2, a), (5, b)) if int(rows[9][i+6]) != bit]
            probe = observe(*edits)
            hit = a == 0 and b == command
            require(probe[15][6:9] == "001" and probe[16][7:9] == "11" and
                    alarm(probe[23]) == hit, start, "wrong gate")
            date(probe, 9, 8)
            date(probe, 17, 16 if hit else 8)
            outcomes.append((a, b, alarm(probe[23]), 33 if hit else 25))
    sensitive = []
    for i in (3, 4):
        probe = observe((8, i))
        if clocked(probe[17]) and not alarm(probe[23]):
            date(probe, 9, 8)
            date(probe, 17, 8)
            sensitive.append(i)
    require(bool(sensitive), start, "no decisive written data")
    changed = tuple(i for i in range(3, 6) if rows[8][i+6] != rows[16][i+6])
    require(bool(changed), start, "unchanged operand cells")
    for i in changed:
        probe = observe((16, i))
        require(not alarm(probe[23]), start, "restored data failed to suppress alarm")
        date(probe, 17, 8)
    return Trial(start, command, tuple(outcomes), tuple(sensitive), changed,
                 transfer_test(word, index+2, backend))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--word", type=lambda s: int(s, 0), default=3)
    cli.add_argument("--rounds", type=int, default=240)
    cli.add_argument("--trial", type=int, help="check a triple starting in this round")
    args = cli.parse_args()
    if args.trial is not None:
        print(trial(args.word, args.trial))
        return
    events = replay(args.word, args.rounds)
    print(f"Checked {len(events)} rounds and {sum(e.short for e in events)} short instructions.")
    print(f"Actual comparison hits {sum(e.hit for e in events)}.")
    print(f"First ten triple starts in ordinary ticks {[8*i for i in cycles(events)[:10]]}.")


if __name__ == "__main__":
    main()
