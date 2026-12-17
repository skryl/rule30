"""Check the generated tap and controller without expanding its immense padding."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin, schedule, upper
from research.compass_queue.flare_relay.compass_queue_flare_relay import PROGRAM
from research.compass.tally.compass_tally import evolve
from research.forward_loom.relay_all.forward_loom_relay_all import CHECK, HIT, ID, INSPECT, reference
from research.forward_loom.switch.forward_loom_switch import PROFILE, build, evaluate, plate
from research.general.rule30.rule30 import binary

RESET = (0, 1, 1)
TICK = (0, 2, 1)
OFF = (2, 2, 2)
ORIGIN = raw_origin(PROGRAM)


def commands(word):
    """Two passes, skipping the first one except for an immediate slot-one hit."""
    k = binary(word).find("1")
    if k < 0:
        return [ID]*len(word)+[OFF]+[ID]*(len(word)+1)
    one, two = [ID]*len(word), [ID]*len(word)
    if k % 3 == 1:
        one[k] = HIT
    for i in range(k+1, len(word)):
        if word[i] == "1":
            one[i], two[i] = INSPECT[i%3], TICK
    return one+[RESET]+two+[CHECK[1]]


def start(word, head):
    return ((0, 2), (1, 0), (2, 1))[len(word)%3][head]


@dataclass(frozen=True)
class Record:
    batch: str
    contact: int
    first_if_marked: int
    marked: bool
    edited: bool


def check(word):
    s = schedule(PROGRAM, word, 0, ORIGIN)
    if launch(0, word)+s.strobes != launch(s.address, s.writes):
        raise AssertionError("launch mismatch")
    n = len(word)
    wait = ORIGIN.period << (3*n+9*(3*n+4))
    first = s.opening+31+21736*(1+wait+2*n+2)
    if s.opening > wait:
        raise AssertionError("contact after padding")
    ops = build(commands(word))
    head = s.writes.startswith("1")
    yes = evaluate(ops, start(word, head)) == 0
    edit = evaluate(ops, start(word, not head)) == 0
    if yes != reference(word) or s.writes and not (yes or edit):
        raise AssertionError(("source", word))
    return Record(s.writes, s.opening, first, yes, edit)


def tap(word):
    """Actual moving Rule 30 upper cells, followed by the 15-tick conversion."""
    s = schedule(PROGRAM, word, 0, ORIGIN)
    k = s.address+1
    polarity = 1 ^ (upper(ORIGIN, k, 1 << s.address) & 1)
    top = upper(ORIGIN, k, launch(0, word)+s.strobes)
    head = (top & 1) == polarity
    if head != s.writes.startswith("1"):
        raise AssertionError(("tap", word))
    lower = int(plate(124-40*15, 21)[::-1], 2) | (202 << 21)
    state = evolve(lower | (top << 30), 15) & 1023
    if state not in PROFILE[1-(top & 1)]:
        raise AssertionError(("conversion", word, state))
    return top


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0011")
    parser.add_argument("--tap", action="store_true", help="expensive past three input bits")
    args = parser.parse_args()
    print(check(args.word))
    if args.tap:
        print("physical contact bit", tap(args.word) & 1)
