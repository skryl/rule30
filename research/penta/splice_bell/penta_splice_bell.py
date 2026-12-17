"""Finite Splice programs with a stationary end-of-program Flare alarm."""

from argparse import ArgumentParser
from itertools import product

from research.compass.four_signed.compass_four_signed import inverse
from research.flare.first.flare_first import bit
from research.flare.pin.flare_pin import KEY as APERTURE, place, prepare
from research.general.orbits.orbits import cone, first, sample
from research.penta.splice.penta_splice import bits, CLOCK, KEY, PACKET
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


def layout(n):
    when = 65*n+4
    where = place(when)
    start = where+27*n-3
    due = when+2*where-3
    return start, when, where, due


def western(program, backend="auto"):
    """Build the complete western program tape before choosing any accumulator."""
    n = len(program)
    start = layout(n)[0]
    # The final west is a single constant row relative to the last register.
    origin = place(4)-3
    wall = prepare(50 << 1, 4)
    tape = cone(wall, origin-(start-13-92*n), origin)

    def put(tape, q, width=19):
        return inverse(13, tape+bits(_evolve(q, 13), width), backend)

    for p, b in reversed(program):
        for _ in range(3):
            tape = put(tape, CLOCK)
        tape = put(tape, KEY[p]+(2 << 16), 18)[:-2]
        tape = put(tape, CLOCK+(b << 18))
    assert len(tape) == start-13
    return tape


def install(tape, d, east=""):
    left = "".join(str(bit(50-i)) for i in range(143))
    return Row(tape+bits(PACKET[d], 8)+east, 13, left)


def pair(d):
    return f"{int(d)}{1-int(d)}"


def table(program):
    """Cyclic tag appendants, one for each possible high in each register pair."""
    rules = [pair((b | d) ^ (not p)) for p, b in program for d in (1, 0)]
    return rules + ["", "0"*(len(rules)+1)+"1"]


def check_source(program, d, raw_heads, edits):
    """Match every literal head, every emitted pair, and the first halt or full loop."""
    tuned = [(p ^ (edits.count(i) % 2), b) for i, (p, b) in enumerate(program)]
    rules = table(tuned)
    tape = pair(d)
    assert len(rules) == len(raw_heads)
    for k, (rule, head) in enumerate(zip(rules, raw_heads)):
        assert tape and tape[0] == str(head)
        if k % 2 == 0:
            assert tape == pair(head)
        if head and k < len(rules)-2:
            assert rule == pair(raw_heads[2*(k//2+1)])
        tape = tape[1:]+(rule if head else "")
    if not tape:
        return True
    assert tape == rules[-1]
    for rule in rules:
        tape = tape[1:]+(rule if tape[0] == "1" else "")
    assert tape == rules[-1]
    return False


def requests(n):
    start, when, where, _ = layout(n)
    for i in range(n+1):
        t, a = 65*i, start-27*i
        yield t, a-1, 9
        yield t+1, a+6, 1
        if i < n:
            yield t+13, a-22, 19
    yield when, where-9, 10


def replay(program, tape, d, edits=(), backend="auto", east="", full=True):
    """The optional edits toggle one generated instruction bit per selected operation."""
    n = len(program)
    start, when, where, due = layout(n)
    if not all(0 <= i < n for i in edits):
        raise ValueError("instruction index outside program")
    flips = [(65*i+13, start-27*i-4) for i in edits]
    x = install(tape, d, east)
    name, received = sample(x, requests(n), backend, flips=flips)
    states = [int(d)]
    commands = []
    heads = []
    for i, (p, b) in enumerate(program):
        first_word, odd, instruction = received[3*i:3*i+3]
        assert first_word == str(int(b))+bits(PACKET[d], 8)
        heads.extend([int(first_word[-1]), int(odd)])
        # The native runner samples before the requested changes at each tick.
        generated = b | d
        assert instruction == bits(KEY[p]+(2 << 16)+(generated << 18), 19)
        generated ^= edits.count(i) % 2
        commands.append(generated)
        d = generated ^ (not p)
        states.append(d)
    assert received[-3][1:] == bits(PACKET[d], 8)
    heads.extend([int(received[-3][-1]), int(received[-2])])
    assert check_source(program, states[0], heads, edits) == bool(d)
    assert received[-1] == APERTURE+str(int(d))
    tick = None
    if full:
        _, tick = first(x, "00", due, name, site=2, vertical=True, flips=flips)
        assert tick == (due if d else None)
        _, spatial = first(x, "0011", due+1, name, site=-2, flips=flips)
        assert spatial == (due+1 if d else None)
    return states, commands, tick


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*", metavar="PB", help="mode p, operand b")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", type=int, action="append", default=[])
    parser.add_argument("--all", action="store_true", help="test every subset of instruction edits")
    parser.add_argument("--quick", action="store_true", help="skip stationary scan through deadline")
    args = parser.parse_args()
    if any(word not in ("00", "01", "10", "11") for word in args.program):
        parser.error("operations are 00, 01, 10 or 11")
    program = [tuple(map(int, pair)) for pair in args.program or ["00", "10", "11", "00"]]
    n = len(program)
    tape = western(program, args.backend)
    start, when, where, due = layout(n)
    print("register", start+7, "opening", (when, where), "deadline", due)
    options = ([i for i, on in enumerate(case) if on] for case in product((0, 1), repeat=n))
    for edits in (options if args.all else [args.edit]):
        for d in (0, 1):
            states, signals, hit = replay(program, tape, d, edits, args.backend, full=not args.quick)
            print("edits", edits, "register", states, "command bits", signals,
                  "first 00", hit if not args.quick else "unchecked")


if __name__ == "__main__":
    main()
