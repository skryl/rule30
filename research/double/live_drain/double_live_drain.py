"""Observe a six-instruction conditional drain on a single Rule 30 run."""

from dataclasses import dataclass

from research.double.live.double_live import detector, seed
from research.general.orbits.orbits import sample

START = -187
WIDTH = 190
ALARM = detector(False)


def install(x, y, word=0):
    """One sparse X unit per four slots, one duplicated Y bead per pair."""
    if min(x, y, word) < 0:
        raise ValueError("expected natural numbers")
    length = 4*x + 2*y + 2
    b = ("0100" * x).ljust(length, "0")
    c = ("11" * (y+1)).ljust(length, "0")
    return seed(b, c, word | 1)


def control(raw):
    """Five current cells give the instruction at every checkpoint."""
    if len(raw) != WIDTH:
        raise ValueError("expected a window on sites -187 through 2")
    if raw[-START] == "0":
        return "stop"
    if raw[-1-START] == "1":
        return "test" if raw[-65-START] == "1" else "gate"
    if raw[-59-START] == "0":
        return "sink"
    return "loop" if raw[1-START] == "1" else "extra"


def more(pc, raw):
    if pc in ("loop", "extra"):
        return raw[-187-START] == "0"
    if pc in ("test", "gate"):
        return raw[1-START] == "1"
    if pc == "sink":
        return raw[-121-START] == "1"
    return False


def follow(pc, positive):
    if pc == "loop":
        return ("test" if positive else "gate"), 122
    if pc == "test":
        return ("extra" if positive else "loop"), 6
    if pc == "gate":
        return ("stop", 1) if positive else ("sink", 6)
    if pc == "extra":
        return ("loop" if positive else "sink"), 128
    if pc == "sink":
        return "sink", 256
    return "stop", 0


@dataclass(frozen=True)
class Replay:
    visits: tuple
    hits: tuple


def observe(row, ticks, backend="auto", *, flip=None):
    """Read one operand per instruction and every tick of the fixed alarm.

    Optional flip is a physical tick at which to invert site 1 before
    reading the instruction. The row contains all control indications.
    """
    if ticks < 0 or (flip is not None and not 0 <= flip <= ticks):
        raise ValueError("invalid observation or edit time")
    edit = None if flip is None else (flip, 1)
    windows = ((t, START, WIDTH) for t in range(ticks+1))
    _, samples = sample(row, windows, backend, flip=edit)
    if flip is not None:
        # The sampler evolves from the flipped bit after taking this sample.
        word = samples[flip]
        i = 1-START
        samples[flip] = word[:i] + str(1-int(word[i])) + word[i+1:]
    hits = tuple(t for t, bits in enumerate(samples) if bits[-64-START:] == ALARM)
    visits = []
    t = 0
    expected = "loop"
    while t <= ticks:
        pc = control(samples[t])
        if pc != expected:
            raise ValueError(f"unexpected physical PC at tick {t}")
        value = more(pc, samples[t])
        visits.append((t, pc, value))
        expected, duration = follow(pc, value)
        if not duration:
            break
        t += duration
    return Replay(tuple(visits), hits)
