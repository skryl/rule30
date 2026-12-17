"""Recognize three spaced highs using only a stream of raw command bits."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track


def signals(bits):
    """Yield the index of the third high as soon as it is read."""
    window = deque(maxlen=21)
    for t, bit in enumerate(bits):
        if bit not in ("0", "1"):
            raise ValueError("expected a binary command")
        window.append(bit)
        if len(window) == 21 and window[0] == window[10] == window[20] == "1":
            yield t


@dataclass(frozen=True)
class Result:
    fired: tuple[int, ...]
    empty: int | None
    highs: tuple[int, ...]


def replay(payload, word, commands=1200):
    """Indices are zero-based. A missing empty date means the bound was reached."""
    if not payload or commands < 0:
        raise ValueError("need a nonempty program word and a nonnegative command limit")
    rules = track(payload).program.rules
    queue = deque(encode(word))
    bits = []
    for t in range(commands):
        if not queue:
            break
        bit = queue.popleft()
        bits.append(bit)
        if bit == "1":
            queue.extend(rules[t % 8])
    return Result(tuple(signals(bits)), None if queue else len(bits),
                  tuple(i for i, bit in enumerate(bits) if bit == "1"))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", nargs="?", default="00100")
    parser.add_argument("word", nargs="?", default="00000")
    parser.add_argument("--commands", type=int, default=1200)
    args = parser.parse_args()
    result = replay(args.payload, args.word, args.commands)
    print("Three-high reports at", result.fired)
    print("First empty date", result.empty if result.empty is not None else "not reached")
    print("Last ten observed highs", result.highs[-10:])
