"""Check a one-time heartbeat interruption on the a0b0c latch inputs.

The only variable part of the row is the five-letter source word.
The direct Rule 30 replay knows nothing about the simulated commands.
The independent queue reference is used only to compare the results.
Pass --all to include the three failures outside the original eight.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import (
    heartbeat_western, latch as control, paired_western,
)
from research.track_lyric.sender.track_lyric_sender import PACKETS, UNIT, VERTICAL, Row, bits, encode, latch, patch

WORDS = tuple("0".join(p) for p in product("01", repeat=3))
# Adjacent cells 168 and 169 followed by the second pickup at 165.
CONTACTS = ("110", "011", "011", "011", "111", "011", "011", "111")
WORDS32 = tuple(f"{i:05b}" for i in range(32))
CONTACTS32 = (
    "110", "011", "110", "011", "011", "011", "011", "011",
    "110", "011", "011", "011", "011", "001", "111", "011",
    "111", "011", "011", "011", "011", "111", "011", "011",
    "011", "110", "011", "011", "011", "110", "011", "011",
)
MISMATCHES = {"01010", "11001", "11101"}
COMMAND = 200


def state(word):
    rules = latch("010").rules
    x = encode(word)
    for k in range(COMMAND):
        x = x[1:]+(rules[k % 8] if x[0] == "1" else "")
    return x


def replay(data, backend="auto", *, positive=False):
    """Raw stationary site −881, pin, returned header and three local inputs."""
    edge = 2*UNIT+183726+len(VERTICAL)-881
    east = (bits(PACKETS[0], 8)+data).ljust(edge, "0")
    if len(east) != edge:
        raise ValueError("input exceeds the three-slot test cone")
    pulses = []
    trip = False
    for k in range(3):
        direct = positive and k > 0
        program = paired_western if direct else heartbeat_western
        west = program((control(5 if k == 1 else 0),), backend)
        points = [(69108, 168, 2), (69116, 165, 1), (69556, -8, 1)]
        points.extend((t+j, -881, 1) for t in (70515, 183726) for j in range(len(VERTICAL)))
        if k < 2:
            points.append((UNIT, 0, len(east)-UNIT))
        name, (pair, late, pin, *window) = sample(Row(west+east, -UNIT), points, backend)
        if k == 1:
            contact = pair+late
            trip = pair[0]+late == "10"
        if k < 2:
            east = window.pop()
            if east[:8] != bits(PACKETS[int(trip)], 8):
                raise AssertionError(("register", k, trip, east[:8]))
        pulse = "".join(window) == VERTICAL*2
        expected = trip if direct else not trip
        if pulse != expected or (pin == "1") != pulse or (window[486] == "1") == pulse:
            raise AssertionError(("pulse", k, pulse, pin, window[486]))
        pulses.append(str(int(pulse)))
    return name, contact, "".join(pulses)


def trials(backend="auto", full=False, *, positive=False):
    words, contacts = (WORDS32, CONTACTS32) if full else (WORDS, CONTACTS)
    for word, expected in zip(words, contacts, strict=True):
        name, raw, train = replay(patch(encode(word)), backend, positive=positive)
        tape = state(word)
        stopped = raw[0]+raw[2] == "10"
        if raw != expected or train != ("111" if positive == stopped else "100"):
            raise AssertionError((word, raw, train, tape))
        if (stopped != (len(tape) == 8)) != (word in MISMATCHES):
            raise AssertionError((word, raw, train, tape))
        yield word, len(tape), name, raw, train


def common(backend="auto", *, flip=False):
    """The same pickup cone occurs in both families for all h >= 15."""
    word = ("01" if flip else "00")+"0"*37998
    name, raw, train = replay(patch(encode(word)), backend, positive=True)
    expected = ("011", "100") if flip else ("110", "111")
    if (raw, train) != expected:
        raise AssertionError((raw, train))
    return ("01·0^37998" if flip else "0^38000"), name, raw, train


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true", help="replay all 32 five-letter words")
    parser.add_argument("--positive", action="store_true", help="emit recurring positive pulses after one pilot")
    parser.add_argument("--common", action="store_true", help="test the shared prefix of the two lifted tapes")
    args = parser.parse_args()
    if args.common:
        print(*common(args.backend), flush=True)
        print(*common(args.backend, flip=True), flush=True)
    for result in trials(args.backend, args.all, positive=args.positive):
        print(*result, flush=True)
    if args.all:
        print("Disagreements with length 8 at command 200", *sorted(MISMATCHES))
