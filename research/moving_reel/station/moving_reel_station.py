"""Three adjacent Rule 110 pins, stationary generated returns and an exact alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import (FINAL, PAIRS, RISE, SIGNAL, flight, instruction)
from research.cyclic.scan_twin.cyclic_scan_twin import TAKE, commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import SPIN, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, packet
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.chain.moving_reel_chain import encoded
from research.moving_reel.loop.moving_reel_loop import COMMAND, successor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_feedback.five.two_feedback_five import PACKETS

PERIOD = 13270
PROMOTE = (12, 23, 1183974)
SETTLE = (12, 15, 4059)
FORWARD = (14, 22, COMMAND[0])
ROTATE = (13, 19, SPIN)
WORDS = ("000", "110", "001", "010")
CODE = (2, 0, 1, 3)
SEND = (7, 0, 6, 1)
ID = "0123"
START = -5043
ANCHOR = 1103
SENSOR = -948


def literal(bits):
    return encoded(*map(int, bits))


def step(bits):
    return "".join(map(str, successor(*map(int, bits))))


@lru_cache(maxsize=6)
def western(maps, backend):
    """Only the table maps are used to compute the western controller."""
    tape = ""
    for mapping in reversed(maps):
        keys = instruction(tuple(CODE[z] for z in table(mapping)))
        tape = control((SETTLE,), tape, backend)
        tape = flight(112, tape, backend)
        tape = control((RISE, ROTATE, ROTATE), tape, backend)
        tape = preload(tape, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
        tape = control((FORWARD, PROMOTE, *commands(keys)), tape, backend)
    validate(len(tape), PERIOD*len(maps), "western width")
    return tape


@dataclass(frozen=True)
class Trace:
    backend: str
    triples: tuple
    answers: str
    alarms: tuple


def replay(bits, maps=(ID,), *, right="0", east="", backend="auto"):
    """Sample one unedited orbit. Search the whole sensor column for the alarm."""
    if len(binary(bits)) != 3 or not maps:
        raise ValueError("supply three initial bits and one or more table maps")
    maps = tuple(maps)
    # Extend one more turn to cover the final column at a negative site.
    tape = western(maps+(ID,), backend)
    row = Row(tape+literal(bits)+binary(east), -len(tape), right=right)
    observations, markers = {}, []
    triples, answers = [bits], []
    for k, mapping in enumerate(maps):
        t = PERIOD*k
        observations[t, -22] = word(COMMAND[0], 22)+literal(bits)
        ans = rule(*map(int, bits))
        answers.append(str(ans))
        result = step(bits)
        validate(literal(result)[2], str(ans), ("literal answer", t))
        observations[t+14, -31] = word(PROMOTE[2], 23)+literal(result)
        rank = WORDS.index(result)
        observations[t+26, -19] = word(PACKETS[TAKE[rank]], 8)
        z = table(mapping)[rank]
        bits = WORDS[z]
        triples.append(bits)
        observations[t+172, -85] = SIGNAL[CODE[z]]
        phase = SEND[z]
        observations[t+216, -109] = packet(phase)
        if phase == 0:
            markers.append(t+ANCHOR)
        observations[t+PERIOD-12, -12] = word(SETTLE[2], 15)+packet(ARRIVE[phase])
    stop = PERIOD*len(maps)
    observations[stop, 0] = literal(bits)
    windows = [(t, SENSOR, 1) for t in range(stop)]
    windows.extend((t, j, len(s)) for (t, j), s in observations.items())
    windows.extend((PERIOD*k+ANCHOR, START, len(SPATIAL)) for k in range(len(maps)))
    windows.sort()
    name, values = sample(row, windows, backend)
    column, hits = [], []
    for (t, j, _), v in zip(windows, values):
        if j == SENSOR:
            column.append(v)
        elif j == START:
            if v == SPATIAL:
                hits.append(t)
        else:
            validate(v, observations[t, j], (t, j))
    validate(hits, markers, "spatial launch words")
    validate(list(starts("".join(column))), markers, "unclocked sensor")
    return Trace(name, tuple(triples), "".join(answers), tuple(hits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("maps", nargs="*", default=[ID]*4)
    parser.add_argument("--right", default="0")
    args = parser.parse_args()
    try:
        print(replay(args.bits, args.maps, right=args.right))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
