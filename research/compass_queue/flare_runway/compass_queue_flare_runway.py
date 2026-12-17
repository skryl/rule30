"""Replay a fixed 16-cell detector on the seven short Queue inputs."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_retry.compass_queue_flare_retry import fuel, tap
from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, MARKER, PLATE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", ""))
DATES = {"": None, "0": None, "1": 3190, "00": None, "01": 2779,
         "10": 27326, "11": 5118}
ALARM = "1010001110011100"
START = 2578
COLD = 28644
EDITS = {"1": {"writer": (0, 74), "marked": (98, 164)},
         "01": {"marked": (6, 69)},
         "11": {"marked": (770, 836)},
         "10": {"writer": (0, 74), "miss": (770, 836), "written": (770, 830),
                "parent": (818, 878), "marked": (7090, 7140)}}


def bits(word):
    if len(binary(word)) > 2:
        raise ValueError("expected a binary word of length at most two")
    if len(word) == 2:
        return fuel(word)
    if word:
        return fuel(word+"1") ^ (1 << 9)
    return fuel("01") ^ (1 << 9) ^ (1 << 10)


def encode(word):
    return Row(f"{MARKER | bits(word) << 42:079b}"[::-1], 0, LEFT)


@dataclass(frozen=True)
class Command:
    index: int
    tape: str
    tick: int
    site: int
    marked: bool


def commands(word):
    """Actual launches through the first marked head or exhaustion."""
    z = bits(word)
    out = []
    for i, (phase, tape) in enumerate(PROGRAM.states(word, 4)):
        t = 2*(launch(3*i, tape)-launch(0, word))
        marked = phase == 1 and tape.startswith("1")
        j = 42+tap(z, 3*i+1)+t
        out.append(Command(i, tape, t, j, marked))
        if marked or not tape:
            break
    return tuple(out)


@dataclass(frozen=True)
class Replay:
    word: str
    edit: str | None
    flip: tuple | None
    launch: int | None
    head: int | None
    hits: tuple
    backend: str


def replay(word, *, edit=None, backend="auto"):
    x = encode(word)
    last = commands(word)[-1]
    if edit is not None and edit not in EDITS.get(word, {}):
        raise ValueError("edit does not occur on this tape")
    flip = EDITS.get(word, {}).get(edit)
    windows = [(t, START, len(ALARM)) for t in range(COLD+137)]
    head = (last.tick, last.site, 1)
    if last.marked:
        windows.insert(last.tick, head)
    mode, raw = sample(x, windows, backend, flip=flip)
    value = None
    if last.marked:
        value = int(raw.pop(last.tick))
        # The sampler returns the value immediately before the designated flip.
        if flip == head[:2]:
            value ^= 1
    hits = tuple(t for t, v in enumerate(raw) if v == ALARM)
    goal = () if edit or DATES[word] is None else (DATES[word],)
    if hits != goal:
        raise AssertionError(("detector", hits, goal))
    if goal and (not last.marked or last.tick >= goal[0]):
        raise AssertionError("report must follow a successful command")
    for t in range(COLD, COLD+137):
        plate = "".join(str(PLATE >> ((i-25*t) % 137) & 1)
                        for i in range(START, START+len(ALARM)))
        if raw[t] != plate:
            raise AssertionError(("plate", t, raw[t], plate))
    return Replay(word, edit, flip, last.tick if last.marked else None, value, hits, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for w in DATES if args.word is None else [args.word]:
        print(replay(w, backend=args.backend))
        for name in EDITS.get(w, {}):
            print(replay(w, edit=name, backend=args.backend))
