"""Two ticks of one physical cell on Panel, Cut or Grove."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.compass_queue.flare_cut import compass_queue_flare_cut as cut
from research.compass_queue.flare_grove import compass_queue_flare_grove as grove
from research.compass_queue.flare_panel import compass_queue_flare_panel as panel
from research.compass_bell.crest_relay.compass_bell_crest_relay import tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def watch(bits):
    """Return the tick completing 00, retaining only the previous bit."""
    zero = False
    for t, b in enumerate(bits):
        if b not in ("0", "1"):
            raise ValueError("expected single bits")
        if zero and b == "0":
            return t
        zero = b == "0"
    return None


def clock_break(bits):
    """First departure from period 11, using a single cell and no phase."""
    delay = [None]*11
    for t, b in enumerate(bits):
        if b not in ("0", "1"):
            raise ValueError("expected single bits")
        old = delay[t % 11]
        if old is not None and old != b:
            return t, old, b
        delay[t % 11] = b
    return None


@dataclass(frozen=True)
class Scan:
    command: int | None
    triple: int | None
    pair: int | None
    missed: int | None
    echo: int | None
    through: int
    engine: str


def replay(word, family="panel", backend="auto", extra=2):
    """Scan raw ticks first. Separately check against literal tag execution."""
    binary(word)
    if extra < 0:
        raise ValueError("negative padding")
    if family == "panel":
        x, w, table = panel.board(word), word, ribbon.TABLE
        slot, period, last = 1, 286, len(w)+2
    elif family == "cut":
        if len(word) < 2:
            raise ValueError("Cut needs a block and a terminal bit")
        w = tape(word[:-1], word[-1])
        x, table = cut.board(w), ribbon.TABLE
        slot, period, last = 1, 572, 2*len(word)+1
    elif family == "grove":
        w = grove.source(word)
        x, table = grove.install(word), grove.TABLE
        slot, period, last = 5, 572, grove.plan(len(word))+len(word)
    else:
        raise ValueError("unknown family")
    last += extra
    end = 40+period*last
    engine, rows = sample(x, ((t, -2, 6) for t in range(end+1)), backend)
    pair = watch(row[4] for row in rows)
    broken = clock_break(row[4] for row in rows)
    if broken != (None if pair is None else (pair, "1", "0")):
        raise AssertionError(("clock", broken, pair))
    triple = next((t for t, s in enumerate(rows) if s[3:] == "000"), None)
    echo = next((t for t, s in enumerate(rows) if s[:4] == "0011"), None)
    command = next((j for j, (q, v) in enumerate(table.states(w, len(table.rules)*last+slot))
                    if q == slot and v.startswith("1")), None)
    expected = (None, None, None)
    if command is not None:
        t = 39+period*(command//len(table.rules))
        expected = (t-1, t, t+1)
    if (triple, pair, echo) != expected:
        raise AssertionError((word, family, expected, triple, pair, echo))
    return Scan(command, triple, pair, None if broken is None else broken[0], echo, end, engine)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("panel", "cut", "grove"))
    p.add_argument("word", help="bits, or - for the empty Panel tape")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    print(replay("" if a.word == "-" else a.word, a.family, a.backend))
