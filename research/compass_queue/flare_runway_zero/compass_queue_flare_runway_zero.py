"""Backward extensions through any number of leading 00 commands."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_runway import compass_queue_flare_runway as initial
from research.compass_queue.flare_runway_live import compass_queue_flare_runway_live as live
from research.general.orbits.orbits import rewind, sample
from research.general.rule30.rule30 import Row, binary


def timing(index):
    """The next zero uses six times 8**index physical ticks."""
    if index < 0:
        raise ValueError("nonnegative index required")
    return 6 * ((8**index - 1) // 7)


def split(word):
    word = binary(word)
    length = 2 * (max(0, len(word)-1) // 2)
    if "1" in word[:length]:
        raise ValueError("only zero pairs before the final one or two bits")
    return timing(length), word[length:]


def encode(word, switched=False, backend="auto"):
    delay, suffix = split(word)
    y = (live if switched else initial).encode(suffix)
    low = -42*delay - ((-17*delay) % 137)
    terminal = "".join(str(y[i]) for i in range(78, low-1, -1))
    data = rewind("0"*delay, terminal, len(terminal), backend)
    if "1" in data[len(data)-delay:]:
        raise AssertionError("incorrect eastern end")
    return Row(data[:len(data)-delay], low, y.left)


@dataclass(frozen=True)
class Replay:
    word: str
    switched: bool
    cells: int
    renewal: int
    suffix: str
    edit: tuple | None
    hits: tuple
    backend: str


def replay(word, switched=False, *, edit=None, backend="auto"):
    delay, suffix = split(word)
    module = live if switched else initial
    x = encode(word, switched, backend)
    y = module.encode(suffix)
    if edit is not None and edit not in module.EDITS.get(suffix, {}):
        raise ValueError("edit does not occur on this payload")
    flip = None
    if edit is not None:
        t, j = module.EDITS[suffix][edit]
        flip = (delay+t, j)
    # Samples are pre-edit at the intervention tick.
    windows = [(t, 78, 1) for t in range(delay)]
    windows.append((delay, -137, 216))
    windows.extend((t, module.START, len(module.ALARM))
                   for t in range(delay+module.COLD+137))
    order = sorted(range(len(windows)), key=windows.__getitem__)
    mode, values = sample(x, [windows[i] for i in order], backend, flip=flip)
    raw = [None] * len(windows)
    for i, value in zip(order, values):
        raw[i] = value
    if any(v != "0" for v in raw[:delay]):
        raise AssertionError("premature renewal")
    if raw[delay] != "".join(str(y[j]) for j in range(-137, 79)):
        raise AssertionError("incorrect payload row")
    hits = tuple(t for t, v in enumerate(raw[delay+1:]) if v == module.ALARM)
    date = module.DATES[suffix]
    expected = () if edit or date is None else (delay+date,)
    if hits != expected:
        raise AssertionError((hits, expected))
    return Replay(word, bool(switched), len(x.data), delay, suffix, flip, hits, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--switched", action="store_true")
    parser.add_argument("--edit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, args.switched, edit=args.edit, backend=args.backend))
