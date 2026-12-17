"""Two full generated sweeps and a one-cell change on a live writer."""
from argparse import ArgumentParser

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.double_relay_bobbin_track.heddle_pace.double_relay_bobbin_track_heddle_pace import signals
from research.flare.first.flare_first import packed, step
from research.general.rule30.rule30 import binary

BASE = 0x63B9508018EA34B3BE9087954C2BAC044B4D7A6581E
SITES = (11, 23)
ORIGINAL = ((1, 12), (2, 12), (3, 24), (4, 25))
RULES = ("10", "010")


def board(bits, east="", right="0"):
    """Input sites carry the complements. Positions from 172 are free."""
    if len(binary(bits)) != 2:
        raise ValueError("expected two input bits")
    z = BASE ^ sum(int(b) << j for j, b in zip(SITES, bits))
    return install(packed(z >> 2, 170) + east, right)


def trace(row, ticks=242, *, erase=False):
    """Exact cones for sites -1 through 25, including the optional edit."""
    if ticks < 0 or (erase and ticks < 34):
        raise ValueError("invalid horizon")
    w = sum(row[j] << (ticks+1+j) for j in range(-1-ticks, 26+ticks))
    for t in range(ticks+1):
        if t == 34 and erase:
            w &= ~(1 << (ticks-t+6))
        yield packed(w >> (ticks-t), 27)
        w = step(w)


def hear(rows):
    """The fixed reader at sites -1, 2 and 5, with no clock input."""
    for t, row in enumerate(rows):
        if row[0] == row[3] == "0":
            yield t, row[6]


def receive(rows, sweeps=2):
    """Recover complete words from the data alone in the certified range."""
    if sweeps <= 0:
        raise ValueError("expected a positive number of sweeps")
    word = ""
    result = []
    for n, (t, digit) in enumerate(hear(rows)):
        if n < 2:
            if digit != "10"[n]:
                raise ValueError("wrong frame")
            continue
        word += digit
        writers = 1+word[:2].count("1")
        if word.endswith("10") and word.count("1") == writers*(len(result)+1):
            start = result[-1][0] if result else 0
            result.append((len(word), t, word[start:]))
            if len(result) == sweeps:
                return result
    raise ValueError("not enough data for all sweep ends")


def check(bits, east="", right="0", *, erase=False, ticks=242):
    """Determine sweep lengths from raw data before comparing the tag run."""
    if erase and bits != "00":
        raise ValueError("the intervention certificate starts with 00")
    rows = list(trace(board(bits, east, right), ticks, erase=erase))
    observed = receive(rows, 5 if erase else 2)
    if observed[-1][1] + 10 > ticks:
        raise ValueError("include the last complete signal window")
    tape = "".join(rows[t][x+1] for t, x in ORIGINAL)
    if tape != "".join(v+str(1-int(v)) for v in bits):
        raise AssertionError(("initial commands", tape))
    command = 0
    for _, end, incoming in [(0, 4, tape)] + observed:
        if len(incoming) != len(tape):
            raise AssertionError(("sweep length", command, incoming, tape))
        for b in incoming:
            if command == 5 and erase:
                if tape[0] != "1":
                    raise AssertionError("expected an active writer")
                tape = "0" + tape[1:]
            if b != tape[0]:
                raise AssertionError(("wrong command", command, b, tape))
            tape = tape[1:] + (RULES[command % 2] if b == "1" else "")
            command += 1
        if command > 4 and end != 23 + 11*(command-5):
            raise AssertionError(("wrong end date", command, end))
    readings = list(hear(rows))
    if [t for t, _ in readings] != list(range(1, ticks+1, 11)):
        raise AssertionError("lost synchronization")
    high = [t+2 for t, b in readings if b == "1" and t+10 <= ticks]
    raw = signals("".join(row[4] for row in rows))
    if raw != high:
        raise AssertionError(("unlabelled contacts", raw, high))
    return observed


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=("00", "01", "10", "11"))
    parser.add_argument("--erase", action="store_true", help="clear x5 at tick 34 for 00")
    args = parser.parse_args()
    for n, t, word in check(args.bits, erase=args.erase):
        print(f"through digit {n:2}   last read at {t:3}   sweep {word}")
