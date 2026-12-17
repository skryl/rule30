"""Canal sender with a generated tag head and a separate pending zero."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import PROGRAM
from research.canal.ballot_screen.canal_ballot_screen import project
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import PACKET
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT

PATCH = (3, 4, 14)
TRIALS = ("ordinary", "head", "decision")
DATES = (0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 21, 30, 33, 41, 47, 50,
         53, 64, 65, 92, 100)
# Positive index i reads B-40+i. Negative index -i complements that cell.
WIRES = ((-41, 42, 49, 40), (40, -43, 48, -39), (44, -45, 48, 39),
         (-45, -44, -47, -40), (-43, 44, -49, 41), (-42, 48, 50, 38),
         (42, 45, -51, -41), (-42, -46, -54, 36), (41, 47, 54, -39),
         (-40, -47, 57, 34), (-39, -55, -58, -40), (40, -56, -57, 41),
         (41, 45, 63, -36))


def _triple(bits):
    if len(binary(bits)) != 3:
        raise ValueError("expected three data bits p, q, c")
    return tuple(map(int, bits))


def _bits(*xs):
    return "".join(str(int(x)) for x in xs)


def initial(bits):
    p, q, c = _triple(bits)
    return _bits(c, 1-q, 0, p, q, 0, 1-c, 0, 0, 1-p, c, 0, 1-c)


def encode(bits, distance=1, east=None):
    p, q, c = _triple(bits)
    if distance < 1:
        raise ValueError("distance must be positive")
    patch = list(RIGHT)
    for i in PATCH:
        patch[i-1] = str(1-int(patch[i-1]))
    patch[0], patch[1], patch[8] = str(1-p), str(q), str(c)
    if east is None:
        return Row("".join(patch), 533*distance+1, LEFT, RIGHT)
    return Row("".join(patch[:530]), 533*distance+1, LEFT, east)


def verify():
    """Check the six shared projections with arbitrary fresh bits on the east."""
    start = (1, 57, 0xB43A3761B3 | PACKET << 41)
    for delay in (0, 13):
        project(start, (34-delay, 25, 0xDE719C))
        project(start, (67-delay, 19, 0x5329C if delay else 0x6B29C))
        project(start, (130-delay, 2, 2 if delay else 3))


def _reference(bits, trial, count):
    tape = initial(bits)
    for k in range(count):
        if k == 19 and trial == "head":
            tape = str(1-int(tape[0]))+tape[1:]
        if k == 20 and trial == "decision":
            assert tape in ("", "1", "01")
            tape = "" if tape == "1" else "1"
        yield tape
        if not tape:
            return
        tape = tape[1:] + (PROGRAM.rules[k % 3] if tape[0] == "1" else "")


def _read(k, row):
    def g(i):
        return int(row[abs(i)]) ^ (i < 0)

    def slot(i, j):
        return str(g(j)) if g(i) else ""

    if k < 13:
        p, q, c, z = map(g, WIRES[k])
        original = _bits(c, 1-q, z, p, q, z, 1-c, z, z, 1-p, c, z, 1-c)
        cells = ((0, c, z), (1, 1-q, 1-z), (3, p, z), (4, q, 1-z),
                 (6, 1-c, z), (9, 1-p, z), (10, c, 1-z))
        return original[k:]+"".join(str(v) for j, present, v in cells if j < k and present)
    if k == 13:
        return (slot(36, 43)+slot(49, 36)+str(g(-43))+slot(-36, -36)+row[49]
                +slot(-49, -43))
    if k == 14:
        return slot(46, 29)+slot(-39, 46)+_bits(g(-29), g(46))+slot(-46, 29)
    if k == 15:
        return 2*slot(-37, -39)+slot(37, 49)+slot(-49, -39)+row[49]+slot(-49, 37)
    if k == 16:
        return slot(-41, 41)+slot(36, 41)+slot(36, -41)+slot(-32, -32)
    if k == 17:
        return slot(34, 40)+slot(-39, -30)+str(g(-33))
    if k == 18:
        return slot(29, -33)+row[30]
    if k == 19:
        return row[18]+slot(-45, 0)
    if k == 20:
        if g(26):
            return "" if g(74) else row[0]+slot(15, 1)
        return row[1]
    if k == 21:
        return slot(25, 2)+slot(23, 1)
    if k == 22:
        return row[14]
    if k == 23:
        return slot(14, 3)
    return row[::-1]


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    flips: tuple[tuple[int, int], ...]
    raw: tuple[int, int, int]
    empty: int | None
    launch: int | None
    contact: int | None
    ack: int | None


def replay(bits, trial="ordinary", distance=1, rounds=6, backend="auto", east=None):
    """Read the unmodified orbit or one diagnostic with a single raw cell changed."""
    if trial not in TRIALS or rounds < 1:
        raise ValueError("unknown trial or nonpositive number of rounds")
    field = encode(bits, distance, east)
    b = 533*distance
    flips = {"ordinary": (), "head": ((53, b-22),), "decision": ((64, b-14),)}[trial]
    requests = [(t, b-40, 75) for t in DATES]
    for n in range(rounds):
        s, t = b-82-82*n, 258*n
        requests.extend([(t+162, s+24, 2), (t+195, s+19, 1), (t+258, s+2, 1)])
    horizon = max(1677*distance+430, requests[-1][0]+100)
    monitor = [(i, -3, 5) for i in range(horizon+1)]
    inlet = [(i, b-41, 17) for i in range(561)]
    windows = sorted(requests+monitor+inlet)
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))
    p, q, c = _triple(bits)
    f = 1-p*q
    pending = f & c
    raw = (int(data[requests[19]][18]), int(data[requests[19]][45]),
           int(data[requests[20]][26]))
    assert raw == (f, 1-pending, 1-((f ^ (trial == "head")) & (1-pending)))
    for t, j in flips:
        # The sampler reports the value before the intervention.
        w = requests[DATES.index(t)]
        i = j-(b-40)
        data[w] = data[w][:i]+str(1-int(data[w][i]))+data[w][i+1:]
    commands = []
    for k, w in enumerate(requests):
        tape = _read(k, data[w])
        commands.append((w[0], tape))
        if not tape:
            break
    assert [z for _, z in commands] == list(_reference(bits, trial, len(requests)))
    empty = None if commands[-1][1] else len(commands)-1
    launch = next((i for i, w in enumerate(inlet) if data[w][:2] == "01"), None)
    contact = next((i for i, w in enumerate(monitor) if data[w][3:] == "01"), None)
    start = "".join(data[w][0] for w in monitor).find("1001")
    ack = None if start < 0 else start+3
    if empty is None:
        delay = 13 if (trial == "decision" and not f) else 0
        assert launch == 129+delay
        assert int(data[inlet[launch]][1:][::-1], 2) == PACKET
        assert (contact, ack) == (1677*distance+delay, 1677*distance+delay+8)
    else:
        assert launch is None and contact is None and ack is None
    return Trace(runner, tuple(commands), flips, raw, empty, launch, contact, ack)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="three binary data cells p, q, c")
    parser.add_argument("--trial", choices=TRIALS, default="ordinary")
    parser.add_argument("--distance", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--east", help="new periodic tail starting at B+531")
    args = parser.parse_args()
    verify()
    result = replay(**vars(args))
    for k, (date, tape) in enumerate(result.commands):
        print(f"{k:3}  tick {date:6}  {tape or 'ε'}")
    print(f"{result.runner}  raw cells {result.raw}  flips {result.flips}  empty {result.empty}  "
          f"launch {result.launch}  contact {result.contact}  acknowledgment {result.ack}")
