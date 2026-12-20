"""Watch a stationary halt at the live latch, without a trial timer."""
from argparse import ArgumentParser
from dataclasses import dataclass

from . import instant, station

SITES = (15, 21, 22)
WORDS = ("01001000", "10100010")


def flash(rows):
    """Stop on the first simultaneous low, checking each current row."""
    return next((t for t, row in enumerate(rows)
                 if all(row[i] == "0" for i in SITES)), None)


def watch(column):
    """Use only the eight most recent samples from site 22."""
    recent = ""
    for t, bit in enumerate(column):
        recent = recent[-7:] + bit
        if recent in WORDS:
            return t, recent
    return None, None


@dataclass(frozen=True)
class Warning:
    engine: str
    tick: int | None
    word: str | None
    report: int | None


def check(engine, rows):
    """Replay examples where the first four trials miss. Check every tick."""
    tick = flash(rows)
    vertical, word = watch(row[22] for row in rows)
    assert tick == vertical
    report = station.sensors(rows)
    if tick is None:
        assert report is None
    else:
        if tick + 29 >= len(rows):
            raise ValueError("extend the replay through the predicted report")
        assert report == tick + 29
    return Warning(engine, tick, word, report)


def ordinary(row, end=1600, backend="auto"):
    if end < 76:
        raise ValueError("run through startup")
    engine, rows = station.read(row, end, backend)
    if any(station.choose(int(rows[t][21:28][::-1], 2)) for t in (0, 11, 22, 33)):
        raise ValueError("need four initial misses to compare the two detectors")
    result = check(engine, rows)
    if result.tick is not None:
        z = int(rows[result.tick-3][21:28][::-1], 2)
        assert z == (39 if result.word == WORDS[0] else 125)
    return result


def plane(word, backend="auto"):
    """The FIFO is read independently of the two stop detectors."""
    engine, rows = instant.raw(word, 420, backend, ())
    basic = check(engine, rows)
    assert bool(instant.observe(rows[91]).tape) == (basic.tick is None)
    if "1" in word[1::2]:
        assert basic.tick is None
        return (basic,)
    assert basic.tick == 91
    tests = []
    for changes in (((30, 30),), ((30, 30), (91, 22))):
        engine, rows = instant.raw(word, 420, backend, changes)
        tests.append(check(engine, rows))
    assert tests[0].tick is None and tests[1].tick == 91
    return basic, *tests


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for w in ("1010", "1011", "1111"):
        for name, outcome in zip(("ordinary", "head changed", "latch restored"),
                                 plane(w, args.backend)):
            print(w, name, outcome)
    for w, row, end in [
        ("0001", station.pairs.encode("0001"), 1500),
        ("1", station.queue.encode("1"), 860),
        ("master", station.install(station.board().initial(66)), 11160),
        ("neutral", station.install(0x1AAA5A8E), 1600),
    ]:
        print(w, ordinary(row, end, args.backend))


if __name__ == "__main__":
    main()
