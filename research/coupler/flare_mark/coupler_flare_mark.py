"""A 27-cell literal 0110 write after a missed Flare contact."""
from dataclasses import dataclass

from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_retry.compass_queue_flare_retry import tap
from research.compass.tally.compass_tally import evolve
from research.coupler.copy.coupler_copy import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("0110",))
MASK_DATES = (1230, 1571, 999, 922, 999, 922, 922, 999,
              922, 922, 889, 922, 889, 922, 999, 999)


def patch(bit):
    if bit not in (0, 1):
        raise ValueError("expected one input bit")
    return 0x60F6C78 | bit << 21


def launches(bit, steps=5):
    """Translate logical CTS states to physical ticks of the period-two clock."""
    patch(bit)
    initial = 2*body(str(bit))+5
    return tuple((2*(((2*body(w)+5) << j)-initial), w)
                 for j, (_, w) in enumerate(PROGRAM.states(str(bit), steps)))


def board(bit, links=0):
    if links < 0:
        raise ValueError("expected nonnegative links")
    return Row(f"{patch(bit):027b}"[::-1], 9+13*links, LEFT)


def word(mask):
    if not 0 <= mask < 16:
        raise ValueError("expected a four-bit mask")
    return "".join(str(int(b) ^ (mask >> i & 1)) for i, b in enumerate("0110"))


@dataclass(frozen=True)
class Report:
    backend: str
    starts: tuple
    catch: int | None
    pair_end: int | None
    first_word: int | None


def replay(bit, mask=0, links=0, backend="auto"):
    """Orbit samples precede any diagnostic toggle on the same tick."""
    x = board(bit, links)
    z, a = patch(bit), x.start
    if mask and not bit:
        raise ValueError("the zero input has no generated flag")
    word(mask)
    if evolve(z, 2) >> 24 != 6 or z >> 24 != 6:
        raise AssertionError("header is missing or not periodic")
    if tap(z, 1) != 21 or x[a+21] != bit:
        raise AssertionError("wrong literal input")
    flips = []
    pins = []
    if bit:
        if launches(bit, 1)[1] != (170, word(0)):
            raise AssertionError("wrong logical launch")
        for i, rank in enumerate((2, 3, 4, 5)):
            loc = a+tap(z, rank)
            pins.extend([(0, loc, 1), (170, loc+170, 1)])
            if mask >> i & 1:
                flips.append((170, loc+170))
    through = 1640+26*links
    receiver = [(i, a-6, 17) for i in range(through+1)]
    fixed = [(i, -2, 5) for i in range(through+1)]
    queries = sorted(receiver+fixed+pins)
    mode, out = sample(x, queries, backend, flips=flips)
    values = dict(zip(queries, out, strict=True))
    if bit:
        if "".join(values[q] for q in pins[::2]) != "1111":
            raise AssertionError("bad initial moving taps")
        if "".join(values[q] for q in pins[1::2]) != "0110":
            raise AssertionError("bad generated word")
    highs = [values[q] for q in fixed]
    stream = "".join(w[-1] for w in highs)
    pair = next((i for i in range(1, len(stream)) if stream[i-1:i+1] == "00"), None)
    loss = next((i for i in range(11, len(stream)) if stream[i] != stream[i-11]), None)
    spatial = next((i for i, w in enumerate(highs) if w.startswith("0011")), None)
    arrivals = []
    caught = None
    for i, q in enumerate(receiver):
        w = values[q]
        if i % 11 == 0 and w[6:15] != "000111100":
            raise AssertionError(("rest", i))
        if (w[0] == w[3] == "0") != (i % 11 == 9):
            raise AssertionError(("phase", i))
        if i % 11 == 9 and w[-1] == "0":
            arrivals.append(i)
            if w[-2] == "0":
                caught = i
                break
    expected = MASK_DATES[mask] if bit else None
    alarm = expected+30+26*links if bit else None
    if arrivals != ([20, expected] if bit else []) or caught != expected:
        raise AssertionError((arrivals, caught, expected))
    if pair != loss or loss != alarm or spatial != (alarm+1 if bit else None):
        raise AssertionError((pair, loss, spatial))
    return Report(mode, tuple(arrivals), caught, pair, spatial)


if __name__ == "__main__":
    print("control", replay(0))
    for fault in range(16):
        print(word(fault), replay(1, fault))
