"""Two physical maps for the eight cyclic tag rules with payload 00 or 01."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_bank.hidden_tile_holly_apex_bank import PHASE, TAPS
from research.hidden_tile.holly_apex_socket.hidden_tile_holly_apex_socket import (
    ADAPTER, DELAY, LAND, PINS, leave, load, stamp, switch,
)
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import (
    FULL_COST, board as carrier, compile as program, station,
)
from research.tag_relay_apex.overview.tag_relay_apex_cross_land import (
    ARRIVE, MESSAGES, supply,
)
from research.tag_relay_apex.stamp.tag_relay_apex_stamp import LEFT, pattern
from research.track.signal.track_signal import encode, table

Y_CODE = (0, 2, 1, 15, 4, 13, 9, 3, 6, 7, 8, 10, 11, 12, 5, 14)
CONTACT = 439801
SITE = 42489


def check_input(payload, bits):
    if payload not in ("00", "01") or len(binary(bits)) != 2:
        raise ValueError("choose payload 00 or 01 and two binary input cells")


def seed(bits):
    return "00"+bits[0]+"000"+bits[1]


def x_words(payload):
    """The sixteen possible X tapes, before encoding the eight-site letters."""
    return (tuple((0, seed(word(i, 2))) for i in range(4))
            + tuple((4, "0"+word(i, 2)[0]+"0"+word(i, 2)[1]) for i in range(4))
            + ((0, "0"), (0, payload), (4, "00"), (4, "001"),
               (4, "010"), (4, "000"), (0, ""), (4, "0")))


def pass_once(payload, config):
    """Run one generation of the literal tag system, retaining the cursor."""
    phase, tape = config
    return next_state(Program(table(payload)), tape, phase)


def next_state(machine, tape, phase):
    last = phase, tape
    for last in machine.states(tape, len(tape), phase):
        pass
    return last


def grammar(payload):
    """Finite codebook for each alphabet, independent of the chosen input."""
    check_input(payload, "00")
    x = tuple((j, encode(w)) for j, w in x_words(payload))
    y = tuple(pass_once(payload, c) for c in x)
    if len(set(x)) != 16 or len(set(y)) != 16:
        raise AssertionError("ambiguous tape encoding")
    return x, y


def gates(payload):
    """Physical maps from TrackCanvasSource. These contain no execution dates."""
    check_input(payload, "00")
    out = (4, 5, 6, 7, 10, 12, 11, 7, 15, 8, 15, 8, 9, 8, 14, 14)
    if payload == "00":
        out = out[:5]+(13, 13, 4)+out[8:]
    return (tuple(Y_CODE[PHASE.index(i)] for i in range(16)),
            tuple(PHASE[out[Y_CODE.index(i)]] for i in range(16)))


def verify(payload):
    """Exhaust all 32 sweeps, independently checking the source and physical scripts."""
    x, y = grammar(payload)
    controls = gates(payload)
    for alphabet, labels, following, outputs, gate in (
        (x, PHASE, y, Y_CODE, controls[0]), (y, Y_CODE, x, PHASE, controls[1])
    ):
        scripts = program(gate)
        for state, i in zip(alphabet, labels, strict=True):
            result = pass_once(payload, state)
            if (state[1] == "") != (i == 5):
                raise AssertionError(("alarm", state, i))
            if station(scripts, i) != gate[i] or result != following[outputs.index(gate[i])]:
                raise AssertionError(("transition", state, i, result, gate[i]))


def contact_check(bits, backend="python"):
    """Small raw 170-tick cone starting at the 11 message, with the requested pair."""
    check_input("01", bits)
    y = supply("", "python")
    packet = word(MESSAGES[3], 38)
    if packet[:2] != "11":
        raise AssertionError("unexpected natural pair")
    x = Row(y+bits+packet[2:], -len(y))
    shell = ARRIVE[(0, 2, 1, 3)[int(bits[::-1], 2)]]
    target = words()[0][shell]
    _, (seen,) = sample(x, [(170, -79, len(target))], backend)
    if seen != target:
        raise AssertionError(("wrong landing", bits, shell, seen))
    return shell


@lru_cache(maxsize=2)
def western(payload, visits, backend="auto"):
    """Only the two public maps and the observation horizon enter this prefix."""
    if visits < 0:
        raise ValueError("negative visit")
    scripts = tuple(program(f) for f in gates(payload))
    y = ""
    for k in reversed(range(visits+1)):
        y = carrier(scripts[k % 2], 0, y, backend=backend).data[:-WIDTHS[0]]
    return y


def board(bits, y, backend="auto"):
    """Load just the two input sites in front of the four-wire adapter."""
    check_input("01", bits)
    west = load(LAND, switch(ADAPTER, leave(y, backend), backend), backend)
    v = int(bits[::-1], 2)
    row = Row(west+word(stamp(v), 26), PINS[0]-len(west))
    if row.start != -DELAY-len(y):
        raise AssertionError("bad loading geometry")
    return row


@dataclass(frozen=True)
class Reading:
    tick: int
    phase: int
    register: int
    cursor: int
    tape: str
    alarm: bool


def observe(x, visits, bits, payload="01", replace=None, cycle=0, backend="auto"):
    """Run one ordinary cone. A nonempty replacement requests a separate intervention."""
    check_input(payload, bits)
    if visits < 0 or cycle < 0:
        raise ValueError("negative visit or cycle")
    if x.start > -DELAY-FULL_COST*visits-LEFT:
        raise ValueError("western prefix is too short to cover the requested cones")
    if "".join(str(x[j]) for j in PINS) != bits+"00":
        raise ValueError("row and input disagree")
    chosen = 3+2*cycle
    edits = []
    if replace is not None:
        check_input(payload, replace)
        if payload != "01" or bits != "11" or visits <= chosen:
            raise ValueError("replacement needs the 01 / 11 run through the next X visit")
        when = DELAY+chosen*FULL_COST+CONTACT
        edits = [(when, SITE+j) for j, v in enumerate(replace) if v == "0"]
    # Ask for raw strips, pins and the ordinary message before comparing to any source state.
    points = []
    for k in range(visits+1):
        t = DELAY+FULL_COST*k
        points.append((t, -LEFT, LEFT+38))
        points.extend((t+663, j, 1) for j in TAPS[:4])
        if k < visits:
            points.append((t+CONTACT, SITE, 38))
    engine, windows = sample(x, points, backend, flips=edits)
    frames, data, marker = [], iter(windows), pattern(backend)
    book = grammar(payload)
    current = (0, encode(seed(bits)))
    for k in range(visits+1):
        strip = next(data)
        raw = "".join(next(data) for _ in range(4))
        v = int(raw[::-1], 2)
        i = PHASE[v]
        labels = Y_CODE if k % 2 else PHASE
        actual = book[k % 2][labels.index(i)]
        hit = strip.startswith(marker)
        if actual != current or hit != (not actual[1]):
            raise AssertionError((k, "source", current, actual, hit))
        if not strip[LEFT:].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError((k, "packet", v))
        frames.append(Reading(DELAY+FULL_COST*k, i, v, *actual, hit))
        if k < visits and next(data) != word(MESSAGES[i], 38):
            raise AssertionError((k, "intermediate message", i))
        if replace is not None and k == chosen:
            # Replace two one-hot Y letters, retaining every other letter and all four spacers.
            j, tape = current
            for start, b in zip((20, 52), replace, strict=True):
                if tape[start:start+8] != encode("1", 2):
                    raise AssertionError("missing active Y record")
                tape = tape[:start]+encode(b, 2)+tape[start+8:]
            current = j, tape
        current = pass_once(payload, current)
    return engine, tuple(frames)


def replay(bits, visits, payload="01", replace=None, cycle=0, backend="auto"):
    check_input(payload, bits)
    x = board(bits, western(payload, visits, backend), backend)
    return observe(x, visits, bits, payload, replace, cycle, backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", choices=("00", "01", "10", "11"))
    parser.add_argument("--payload", choices=("00", "01"), default="01")
    parser.add_argument("--visits", type=int, default=2, help="last visit, numbered from zero")
    parser.add_argument("--replace", help="diagnostic only, set the two Y contacts")
    parser.add_argument("--cycle", type=int, default=0, help="which recurring 11 contact to change")
    parser.add_argument("--local", action="store_true", help="check both gates and a 170-tick landing only")
    args = parser.parse_args()
    verify(args.payload)
    if args.local:
        print("All 32 transitions, shell", contact_check(args.bits))
        return
    engine, frames = replay(args.bits, args.visits, args.payload, args.replace, args.cycle)
    print("backend", engine, "diagnostic" if args.replace else "ordinary")
    print("tick    phase register cursor alarm queue")
    for r in frames:
        print(r.tick, r.phase, word(r.register, 4), r.cursor, int(r.alarm), r.tape or "empty")


if __name__ == "__main__":
    main()
