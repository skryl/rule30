"""A lower stationary receiver that rejects the first Sentry flag.

The detector is the fixed word GUARD at sites 7 through 33 on every
tick. The periodic updates and probe times are used for verification.
An optional single edit is confined to its own diagnostic run.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.watch_head.sentry.watch_head_sentry import CORE, PIN, VALID, WRITE, board, tick
from research.watch.program.watch_program import STABLE


BASE = CORE % (1 << 26)
LINE = 0xF771F
ALLOWED = frozenset(i for i in range(32) if 0xE6D7E457 >> i & 1)
RAW = "10100"
GUARD = "111100010111010101001000000"


def frontier():
    """All 31-bit prefixes under arbitrary incoming bits at every tick."""
    s = {BASE | (i << 26) for i in ALLOWED}
    for t in range(21):
        yield s
        if t == 15:
            s = {x for x in s if not (x >> 26 & 1)}
        s = {tick(x | (b << 31), 958 >> (t % 10) & 1) % (1 << 31)
             for x in s for b in (0, 1)}


def safe():
    """Track all thirteen low bits of every stable state for one period."""
    s = set(STABLE)
    for t in range(11):
        yield s
        s = {tick(x | (b << 13), 958 >> (t % 10) & 1) % 8192
             for x in s for b in (0, 1)}


@dataclass(frozen=True)
class Record:
    tape: int
    change: str | None
    flag: int
    restored: int | None
    later: int | None
    raw: int
    payload: int
    first: int | None
    stable: int | None


def number(bits):
    return int(bits[::-1], 2)


def replay(bit, change=None, backend="auto"):
    place = board(bit)
    if change not in (None, "sender", "pin") or (change == "sender" and not bit):
        raise ValueError("unknown comparison")
    flip = {"sender": WRITE, "pin": PIN}.get(change)
    windows = [(t, 0, 59) for t in range(25001)]
    mode, rows = sample(place.row, windows, backend, flip=flip)
    flag = next(t for t, x in enumerate(rows) if x[25:29] == "0110")
    raw = next(t for t, x in enumerate(rows) if x[22:27] == RAW)
    payload = number(rows[raw][27:34])
    first = next((t for t, x in enumerate(rows) if x[7:34] == GUARD), None)
    # The stable set requires the intact clock. Its first 01 ends the
    # interval in which a positive-site prefix certifies continued silence.
    limit = next((t for t, x in enumerate(rows) if x[:2] == "01"), len(rows))
    stable = next((t for t in range(0, limit, 10)
                   if number(rows[t][1:14]) in STABLE), None)
    if first is None and stable is None:
        raise AssertionError("no report or silence certificate")
    if first is not None and stable is not None and first >= stable:
        raise AssertionError("report after entering a closed silent set")

    # Verify the autonomous lower receiver at all rounds up to its first
    # trip. It does not reset its phase or jump over the earlier 0110.
    z = number(place.row.data[26:])
    for t in range(raw):
        x = rows[t]
        if t % 20 == 0 and (number(x[1:27]) != BASE or z % 32 not in ALLOWED):
            raise AssertionError(("receiver invariant", t))
        if number(x[27:59]) != z % (1 << 32) or int(x[26]) != LINE >> (t % 20) & 1:
            raise AssertionError(("upper word", t))
        if t % 20 == 15 and bool(z & 1) != (t + 1 == raw):
            raise AssertionError(("trip gate", t))
        if flip and t == flip[0]:
            z ^= 1 << (flip[1] - 27)
        z = tick(z, LINE >> (t % 20) & 1)
    if raw % 20 != 16 or payload != z % 128 or (first == raw) != (payload == 1):
        raise AssertionError(("qualified trip", raw))

    def ready(x):
        return number(x[1:29]) == CORE and number(x[29:33]) in VALID

    restored = next((t for t in range(flag + 1, raw, 20) if ready(rows[t])), None)
    later = next((t for t in range(flag + 1, raw) if rows[t][25:29] == "0110"), None)
    return mode, Record(bit, change, flag, restored, later, raw, payload, first, stable)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for value in (0, 1):
        print(*replay(value, backend=args.backend))
    if args.diagnostic:
        for value, edit in ((1, "sender"), (0, "pin"), (1, "pin")):
            print(*replay(value, edit, args.backend))
