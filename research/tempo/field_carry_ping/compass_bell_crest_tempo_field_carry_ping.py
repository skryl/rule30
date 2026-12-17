"""Four raw samples to hear rising marks. Six to hear all Peal marks."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_choral.compass_bell_crest_tempo_field_carry_choral import PERIOD, STATION, chime, peal, recur, supply
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

GAP = 793


def _dates(hits):
    while hits:
        bit = hits & -hits
        yield bit.bit_length()-1
        hits ^= bit


def scan(column):
    """Scan every complete window using shifts, with no source data or turn origin."""
    bits = int(binary(column)[::-1] or "0", 2)
    low_pair = ~(bits | (bits << GAP)) & ((1 << len(column))-1)
    first = low_pair & (bits << (2*PERIOD)) & (bits << (PERIOD+GAP))
    second = low_pair & (bits << (3*PERIOD)) & (bits << (2*PERIOD+GAP))
    return tuple(_dates(first)), tuple(_dates(first | second))


@dataclass(frozen=True)
class Result:
    backend: str
    ticks: int
    onsets: tuple
    reports: tuple
    steps: tuple


def replay(word, *, extra=1, backend="auto"):
    """Compare a direct one-site Rule 30 replay to the literal 32-slot source."""
    if extra < 0:
        raise ValueError("extra turns must be nonnegative")
    controls = peal.deck(word)
    turns = len(controls)+1+extra
    data = supply(chime.menu(recur.literal(controls), turns), backend)
    row = Row(data+"01", -len(data))
    end = PERIOD*(turns-1)+9229
    mode, samples = sample(row, ((t, STATION, 1) for t in range(end)), backend)
    onsets, reports = scan("".join(samples))
    pairs = chime.source(controls, turns)
    marked = [(PERIOD*k+9228, i+1) for k, (i, a, b) in enumerate(pairs) if a and b]
    dates = tuple(t for t, _ in marked)
    starts = tuple(t for t in dates if t-PERIOD not in dates)
    if (onsets, reports) != (starts, dates):
        raise AssertionError(("wrong report", onsets, reports, starts, dates))
    return Result(mode, end, onsets, reports, tuple(i for _, i in marked))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--extra", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, extra=args.extra, backend=args.backend))
