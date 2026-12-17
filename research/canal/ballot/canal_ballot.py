"""Forced histories of the natural three-pin Poll receiver."""
import argparse
from dataclasses import dataclass

from research.canal.ancestry.canal_ancestry import parents
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS
from research.watch_head_canal.poll.watch_head_canal_poll import SITES

WIDTHS = (90, 87, 80, 74, 65, 57, 48)


def mask(bits):
    if len(binary(bits)) != 3:
        raise ValueError("expected three flips in site order")
    return sum(1 << (j-1) for b, j in zip(bits, SITES) if b == "1")


def field(phase, width):
    return sum((COLUMNS[-i-1] >> (phase % 13) & 1) << i for i in range(width))


def history(bits):
    """Return forced prefixes. The last distance tested is six ticks."""
    v = field(11, WIDTHS[0]) ^ mask(bits)
    result = [v]
    for j, (n, k) in enumerate(zip(WIDTHS, WIDTHS[1:])):
        choices = {u % (1 << k) for u in parents(11-j, n, v)}
        if not choices:
            break
        if len(choices) != 1:
            raise AssertionError(("not forced", bits, j, choices))
        v = choices.pop()
        result.append(v)
    return tuple(result)


def defects(bits, delay):
    """Changed sites at the indicated number of ticks before the vote."""
    words = history(bits)
    if type(delay) is not int or not 0 <= delay <= 5 or delay >= len(words):
        raise ValueError("not an available preparation depth")
    z = words[delay] ^ field(11-delay, WIDTHS[delay])
    return tuple(i+1 for i in range(z.bit_length()) if z >> i & 1)


def install(bits, delay):
    """An ordinary two-sided phase-(11-delay) field with the forced changes."""
    changes = defects(bits, delay)
    left = "".join(str(v >> (11-delay) & 1) for v in COLUMNS)
    patch = list(left[::-1])
    for j in changes:
        patch[j-1] = str(1-int(patch[j-1]))
    return Row("".join(patch), 1, left, left[::-1])


@dataclass(frozen=True)
class Reading:
    changes: tuple[int, ...]
    first: int | None
    western: int | None


def replay(bits, delay, *, backend="auto"):
    """Test the entire Poll aperture, both alarms and the normalized packet."""
    x = install(bits, delay)
    windows = [(t, -41, 60) for t in range(451)]
    windows.insert(delay, (delay, -20, 319))
    _, out = sample(x, windows, backend)
    vote = out.pop(delay)
    target = install(bits, 0)
    if vote != "".join(str(target[i]) for i in range(-20, 299)):
        raise AssertionError("missing Poll header")
    first = next((t for t, q in enumerate(out) if q[41:43] == "01"), None)
    western = next((t for t, q in enumerate(out) if q[:2] == "01"), None)
    expected = (156+delay, 285+delay) if bits.count("1") >= 2 else (None, None)
    if (first, western) != expected:
        raise AssertionError((first, western, expected))
    if western is not None and int(out[western][1:17][::-1], 2) != 0xADB:
        raise AssertionError("wrong packet at the western station")
    return Reading(defects(bits, delay), first, western)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bits", help="toggle sites 24, 30 and 41, in order")
    p.add_argument("delay", type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(replay(args.bits, args.delay, backend=args.backend))
