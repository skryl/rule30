"""Drive a nine-way card from two eastern cells, then check each later idle card."""

from argparse import ArgumentParser
from itertools import product

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, tables
from research.drum.pitch_logic_east.drum_pitch_logic_east import LAMP, launch, upstream
from research.drum.pitch_logic_nine.drum_pitch_logic_nine import Card, MODES
from research.drum.pitch_logic_selector.drum_pitch_logic_selector import Contact
from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import triple

# Six blocks preserve the register. Lamp positions 2 and 3 both stay dark.
GAP = tuple(q for op in (1, 2, 2, 2, 13, 5) for q in tables()[0][op])


def suffix(program, wait):
    if not program:
        raise ValueError("need at least one card")
    if not isinstance(wait, int) or wait < 0:
        raise ValueError("expected a nonnegative card delay")
    seq = tuple(q for card in program for q in card.commands())
    return GAP*(1+9*wait) + seq + tables()[0][0]


def install(program, u, right="0", *, wait=0):
    return launch(suffix(tuple(program), wait), u, right, 3)


def replay(program, u, backend="auto", right="0", *, flip=False, wait=0):
    """The optional one-site diagnostic toggles only the lamp at block 92."""
    program = tuple(program)
    commands = suffix(program, wait)
    row = launch(commands, u, right, 3)
    before = upstream(u, flip, 3)
    first = 54*(4+wait)
    last = first+54*len(program)
    before.extend(((39*210-17+13*i, -18*210-26-6*i, 19), f"{q:019b}"[::-1])
                  for i, q in enumerate(commands[:-1]))
    pins = [(39*k, -18*k-1, 6 if k % 54 == 0 and k >= first else 1)
            for k in range(210, last+1)]
    packets = [(39*k-17, -18*k-7, 20) for k in range(first, last+1, 54)]
    lamps = [(39*k+8, -18*k-1, 1) for k in range(210, last) if k % 6 in (2, 3)]
    points = sorted(set(pins+packets+lamps).union(loc for loc, _ in before))
    name, data = sample(row, points, backend, flip=LAMP if flip else None)
    raw = dict(zip(points, data))
    for loc, expected in before:
        if raw[loc] != expected:
            raise AssertionError(("transfer", loc, raw[loc], expected))
    for i, loc in enumerate(pins, 210):
        if loc[2] == 1 and raw[loc] != "0":
            raise AssertionError(("pin", i, raw[loc]))
    paused = (first-210)//3
    if any(raw[loc] != "0" for loc in lamps[:paused]):
        raise AssertionError("lamp during quiet gap")
    trace, history = [], []
    expected = u ^ (2 if flip else 0)
    for j, packet in enumerate(packets):
        bits = raw[pins[first-210+54*j]]
        observed = int(bits[0]+bits[3], 2)
        if observed != expected or int(bits[5]) != (expected != 3):
            raise AssertionError(("register", j, bits, expected))
        if int(raw[packet][::-1], 2) != ENTRY[observed]:
            raise AssertionError(("packet", j, raw[packet]))
        trace.append(observed)
        if j == len(program):
            break
        card = program[j]
        b, q = divmod(observed, 2)
        chunk = lamps[paused+18*j:paused+18*(j+1)]
        sent = "".join(raw[loc] for loc in chunk[::2])
        reports = "".join(raw[loc] for loc in chunk[1::2])
        word = triple(card.mode, q, b)
        wanted = "".join(word[i//3] if i % 3 == card.side else "0" for i in range(9))
        flag = int(card.mode == "stop" and b and not q)
        if sent != wanted or reports != str(flag)+"0"*8:
            raise AssertionError(("lamps", j, sent, reports, wanted, flag))
        history.append(Contact(b, q, reports, sent))
        expected = q ^ (b & card.toggle)
    return name, trace, history


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", choices=("00", "01", "10", "11"), default="10")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--wait", type=int, default=0)
    parser.add_argument("--all", action="store_true", help="all 36 cards, inputs and diagnostic branches")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.wait < 0:
        parser.error("expected a nonnegative delay")
    if args.all:
        count = 0
        for mode, toggle, side, u, flip in product(MODES, (False, True), range(3), range(4), (False, True)):
            name, _, _ = replay((Card(mode, toggle, side),), u, args.backend, wait=args.wait, flip=flip)
            count += 1
        print(name, count, "runs passed")
    else:
        cards = (Card("stop", True, 0), Card("triple", False, 2))
        name, states, events = replay(cards, int(args.input, 2), args.backend,
                                      wait=args.wait, flip=args.flip)
        print(name, " -> ".join(f"{v:02b}" for v in states))
        for i, event in enumerate(events, args.wait+4):
            print(i, "reports", event.reports, "data", event.sends)
