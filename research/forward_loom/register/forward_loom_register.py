"""An autonomous two-cell register on the Flare line."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row

OFFSETS = (0, 4, 5, 7, 10)
SEEDS = (0x13A78, 0x3A78)
LONG = 0x97567D6487D25A78


def update(state, letter):
    """Read-only prediction from the physical samples."""
    if state == 0 and letter & 1:
        return None
    if state == 2:
        if letter in (17, 20):
            return 0
        if letter in (10, 11, 13):
            return 1
        if letter in (26, 27, 29):
            return 3
    elif letter in (14, 15):
        return 1
    return 2


@lru_cache(maxsize=8)
def west(d):
    """A direct bit-by-bit preparation of the countdown below site 22."""
    if d < 0 or d % 11 != 7:
        raise ValueError("deadline must be nonnegative and 7 modulo 11")
    start = 22-143*(d+1)
    bottom = 11-32*d
    data = [1]+[int(bit(12+i)) for i in range(10, bottom+d-1, -1)]
    for j in range(d):
        phase = 12-39*(j+1)+11-j
        a, b = int(bit(phase)), int(bit(phase+1))
        for i, v in enumerate(data):
            a, b = v ^ (a | b), a
            data[i] = a
    return ("".join(bit(25+i) for i in range(start, bottom))
            + "".join(str(v) for v in reversed(data))
            + "".join(bit(25+i) for i in range(12-d, 22)))


def encode(y, deadline=None):
    if y < 0 or y % 2048 != 632:
        raise ValueError("expected low eleven bits 0x278")
    strip = "" if deadline is None else west(deadline)
    return Row(strip+bits(y, max(17, y.bit_length())), 22-len(strip), LEFT)


@dataclass(frozen=True)
class Record:
    backend: str
    history: tuple
    accepted: int | None
    deadline: int | None
    first_alarm: int | None


def replay(y, deadline=None, backend="auto", rounds=1000):
    """Observe the same ordinary orbit used by the detector, without edits."""
    row = encode(y, deadline)
    if rounds < 1:
        raise ValueError("expected a positive replay length")
    horizon = 11*rounds+55 if deadline is None else deadline+200
    mode, raw = sample(row, [(u, -2, 38) for u in range(horizon+1)], backend)
    station, signal = (0, "0011") if deadline is None else (8, "000010011")
    alarm = next((u for u, w in enumerate(raw) if w.startswith(signal, station)), None)
    history = []
    expected = (y >> 11) & 3
    accepted = None
    until = rounds if deadline is None else deadline//11+1
    for j in range(until):
        u = 11*j
        if raw[u][24:35] != bits(632, 11):
            raise AssertionError(("lost prefix", j))
        actual = int(raw[u][35:37][::-1], 2)
        if actual != expected:
            raise AssertionError(("register", j, actual, expected))
        p = sum(int(raw[u+z][37]) << i for i, z in enumerate(OFFSETS))
        history.append((actual, p))
        expected = update(actual, p)
        if expected is None:
            accepted = j
            if int(raw[u+11][24:35][::-1], 2) != 376:
                raise AssertionError(("missed launch", j))
            break
    if deadline is not None:
        due = None if accepted is None else 11*accepted+40
        if alarm != (due if due is not None and due < deadline else None):
            raise AssertionError(("deadline", alarm, due))
    elif accepted is not None:
        if alarm != 11*accepted+66:
            raise AssertionError(("unguarded report", alarm, accepted))
    elif alarm is not None and alarm < 11*rounds+66:
        raise AssertionError(("early alarm", alarm))
    return Record(mode, tuple(history), accepted, deadline, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    for d in (95, 117, 128):
        for seed in SEEDS:
            print(hex(seed), replay(seed, d, args.backend))
    if args.long:
        result = replay(LONG, backend=args.backend)
        print("long run", result.backend, result.accepted, result.first_alarm)
