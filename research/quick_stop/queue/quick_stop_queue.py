"""Replay the seven direct Queue inputs on the autonomous site-3 clock."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_runway.compass_queue_flare_runway import bits, tap
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.free.quick_stop_free import EARLY, install, verify
from research.general.rule30.rule30 import Program

PROGRAM = Program(("1", "", ""))
STRIP = 0x6A4B24A1A5A8E
DATES = {"": None, "0": None, "1": 648, "00": None, "01": 395,
         "10": None, "11": 901}
CHANGES = {
    "1": {"writer": (0, 86), "child": (98, 176)},
    "01": {"marked": (6, 81)},
    "11": {"initial": (0, 78), "late": (770, 848)},
}


def encode(word):
    return install(STRIP | (bits(word) << 53))


@dataclass(frozen=True)
class Command:
    phase: int
    tape: str
    tick: int
    site: int | None
    marked: bool


def commands(word):
    """Follow the literal tag program through exhaustion or the first mark."""
    value = bits(word)
    if (evolve(value, 2) ^ value) >> 35 or evolve(value, 1) >> 36 != 1:
        raise AssertionError("wrong raw program")
    path = []
    for i, (p, w) in enumerate(PROGRAM.states(word, 3)):
        tick = 2*(launch(3*i, w)-launch(0, word))
        site = 54+tap(value, 3*i+1)+tick if w else None
        marked = p == 1 and w.startswith("1")
        path.append(Command(p, w, tick, site, marked))
        if marked or not w:
            break
    return tuple(path)


@dataclass(frozen=True)
class Result:
    word: str
    edit: str | None
    flip: tuple | None
    command: int | None
    site: int | None
    trigger: int | None
    operand: int | None
    stop: int | None
    backend: str


def replay(word, *, edit=None, cycles=110, backend="auto"):
    x = encode(word)
    path = commands(word)
    if edit is not None and edit not in CHANGES.get(word, {}):
        raise ValueError("edit unavailable on this input")
    if cycles < 87:
        raise ValueError("at least 87 cycles are needed to cover the source path")
    flip = CHANGES.get(word, {}).get(edit)
    windows = [(t, 0, 28) for t in range(11*cycles)]
    taps = [(c.tick, c.site, 1) for c in path if c.site is not None]
    engine, rows = sample(x, windows, backend, flip=flip)
    observed = sample(x, taps, backend, flip=flip)[1] if taps else []
    for (t, site, _), u in zip(taps, observed, strict=True):
        if flip is None or t <= flip[0]:
            expected = evolve(bits(word), t) >> (site-54-t) & 1
            assert int(u) == expected
    last = path[-1]
    r = verify(engine, rows)
    if edit is None:
        assert last.marked == (r.stop is not None)
        if last.marked:
            assert last.tick < 11*r.launch < r.stop
    if edit is None or edit == "late":
        assert r.stop == DATES[word]
    else:
        assert r.stop is None
        assert "".join(z[3] for z in rows) == EARLY*cycles
    return Result(word, edit, flip, last.tick if last.marked else None,
                  last.site if last.marked else None,
                  11*r.launch if r.launch is not None else None,
                  r.operand, r.stop, engine)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--edits", action="store_true")
    parser.add_argument("--cycles", type=int, default=110)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in DATES if args.word is None else [args.word]:
        print(replay(word, cycles=args.cycles, backend=args.backend))
        if args.edits:
            for edit in CHANGES.get(word, {}):
                print(replay(word, edit=edit, cycles=args.cycles, backend=args.backend))


if __name__ == "__main__":
    main()
