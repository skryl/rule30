"""One-site detection of the marked input to each ternary table."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, START, baseline, starts
from research.tag_relay_apex.synth import tag_relay_apex_trio as trio

LEAD = "E"*11 + "OEE" + ("OEEOEE"+"EOEOEEEE")*2 + "E"*9
INVERSE = tuple(trio.table(LEAD).index(i) for i in range(16))
STEPS = 867
TICKS = STEPS*trio.PERIOD
OFFSET = 14*trio.PERIOD+START


def probe(k):
    pos = 395*k+417
    shift = next(j for j in range(7) if baseline(START + pos % 101 + j))
    return pos + shift


GUARDS = tuple(probe(k) for k in range(15))
PILOT = tuple(trio.PERIOD*d+6 for d in (6, 14, 20, 28))
WINDOW = PILOT[-1]+1


def block(outputs):
    """Preserve the desired transformation through the extra permutation."""
    outputs = tuple(outputs)
    if len(outputs) != 16:
        raise ValueError("expected sixteen outputs")
    return LEAD + trio.compile(outputs[i] for i in INVERSE)


def detect(column):
    """Read only one ordinary column, with all integer starts eligible."""
    return tuple(t for t in starts(column) if t+WINDOW <= len(column)
                 and all(column[t+j] == "1" for j in GUARDS+PILOT))


def logical(script, phase):
    """Check the fixed gaps in the phase sequence independently of the detector."""
    path = [phase]
    for c in script:
        path.append(trio.TABLES[c][path[-1]])
    return tuple(k for k in range(len(path)-28)
                 if all(path[k+d] == 5 for d in (0, 6, 14, 20, 28)))


@dataclass(frozen=True)
class Replay:
    backend: str
    ticks: int
    candidates: int
    hits: tuple


@lru_cache(maxsize=2)
def _prefix(backend):
    # Enough symbols for the entire rolling test at the first pilot.
    return trio.board(LEAD[:43], 0, backend=backend)


def replay(phase, backend="auto"):
    """Replay the first pilot, ending strictly inside the certified cone."""
    from research.hidden_tile.holly.hidden_tile_holly import word
    from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
    from research.general.rule30.rule30 import Row
    if phase not in range(16):
        raise ValueError("expected an input phase in 0..15")
    base = _prefix(backend)
    data = base.data[: -base.start] + word(PHASES[phase], WIDTHS[phase])
    row = Row(data, base.start, "101", "00111")
    end = -row.start+SITE+1
    name, values = sample(row, ((t, SITE, 1) for t in range(end)), backend)
    trace = "".join(values)
    hits = detect(trace)
    if hits != ((OFFSET,) if phase == 5 else ()):
        raise AssertionError((phase, hits))
    return Replay(name, end, len(starts(trace)), hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, nargs="*", default=[5, 0])
    args = parser.parse_args()
    for i in args.phase:
        print(i, replay(i), flush=True)
