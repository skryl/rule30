"""Controlled one-bit register. External pin edits at tick ten of each frame.

Commands give the outcomes for input zero and input one respectively.
H selects the physical alarm. Commands continue even after the first H.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, replace

from research.general.orbits.orbits import cone, sample
from research.quick_stop.overview.quick_stop import EARLY, SEED, cover, tick
from research.quick_stop.free.quick_stop_free import choose, install

# Clear mask, XOR mask. Bit 0 is site 21. No branch on the stored bit.
MASKS = {
    "11": (10142, 644),
    "10": (0, 0),
    "1H": (2, 0),
    "01": (15872, 16286),
    "00": (3998, 3866),
    "0H": (3484, 3354),
    "H1": (7826, 4236),
    "H0": (24, 24),
    "HH": (26, 24),
}
INITIAL = (SEED, 0x2CFA5A8E)
DEFAULT = "11 01 10 1H 01 1H 00 11 H0 10 HH"


def put(z, command):
    clear, toggle = MASKS[command]
    return (z & ~(clear << 20)) ^ (toggle << 20)


def verify_table():
    """Check the full neutral family, allowing an arbitrary new eastern bit."""
    table = cover(False)
    neutral, inputs = table[0][1], table[10][1]
    tested = 0
    for base in inputs:
        for new in range(2):
            z = base | new << 35
            # On an unmodified frame, the operand swaps 42 and 79.
            old = int((tick(z, 1) >> 20 & 127) == 42)
            for code in MASKS:
                assert not ((z ^ put(z, code)) & ~(8191 << 21))
                y = tick(put(z, code), 1) % (1 << 35)
                operand = y >> 20 & 127
                out = code[old]
                if out == "H":
                    assert y % (1 << 20) == 0xA5A8E and choose(operand) == 2
                else:
                    assert y in neutral and operand == (42, 79)[int(out)]
                tested += 1
    return tested


def pulses(row, commands):
    """Turn unconditional pin assignments into the raw runner's XOR edits.

    Only the instantaneous values of the assigned pins enter this conversion.
    No decoded state, expected halt or program transition is consulted.
    """
    end = 11*len(commands)
    lo = 1-end
    z = int(cone(row, lo, 36+end)[::-1], 2)
    for t in range(end):
        if t % 11 == 10:
            pins = z >> end
            diff = pins ^ put(pins, commands[t//11])
            z ^= diff << end
            while diff:
                yield t, (diff & -diff).bit_length()
                diff &= diff-1
        z = tick(z, 0)


@dataclass(frozen=True)
class Trace:
    runner: str
    edits: tuple
    reads: tuple
    alarm: int | None
    clock: str


def replay(commands=DEFAULT, initial=0, backend="auto", tail="0"):
    """Use full Rule 30 rows. Read pins before applying each control pulse."""
    commands = commands.split() if isinstance(commands, str) else tuple(commands)
    if initial not in (0, 1) or any(code not in MASKS for code in commands):
        raise ValueError("expected an initial bit and two-letter commands over 0,1,H")
    row = install(INITIAL[initial], tail)
    row = replace(row, data=row.data.ljust(36-row.start, "0"))
    edits = tuple(pulses(row, commands))
    end = 11*len(commands)+130
    engine, raw = sample(row, [(t, 3, 32) for t in range(end)], backend, flips=edits)
    state, reads, alarm = initial, [], None
    for n, code in enumerate(commands):
        time = 11*n
        a, b = raw[time+3], raw[time+8]
        before = int(raw[time+10][::-1], 2) << 2
        mask = sum(1 << (x-1) for t, x in edits if t == time+10)
        assert before ^ put(before, code) == mask
        if alarm is None:
            assert a[0] == a[28] == "0" and b[0] == b[27] == "1"
            assert a[24] == b[24] == str(state)
            reads.append(int(a[24]))
            if code[state] == "H":
                alarm = time+43
            else:
                state = int(code[state])
    clock = "".join(r[0] for r in raw)
    reports = [t for t in range(4, end) if clock[t-4:t+1] == "11101"]
    assert reports == ([] if alarm is None else [alarm])
    first = next((t for t, v in enumerate(clock) if v != EARLY[t % 11]), None)
    assert first == alarm
    if alarm is not None:
        for t in range(alarm+23, end-44):
            assert clock[t:t+34] != clock[t+11:t+45]
    return Trace(engine, edits, tuple(reads), alarm, clock)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("commands", nargs="?", default=DEFAULT)
    ap.add_argument("--initial", type=int, default=0)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    print("Checked", verify_table(), "local cases")
    r = replay(args.commands, args.initial, args.backend)
    print(r.runner, "external flips", len(r.edits), "site 27", *r.reads, "alarm", r.alarm)
