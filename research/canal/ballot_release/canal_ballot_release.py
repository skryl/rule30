"""A fixed one-site empty alarm on a three-input family of cyclic tag words."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_pending.canal_ballot_pending import DATES as EARLY, PROGRAM, WIRES, _bits, _triple, encode
from research.canal.ballot_screen.canal_ballot_screen import project
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import PACKET

TRIALS = ("ordinary", "head", "slot", "decision")
DATES = EARLY[:19] + (56, 64, 67, 70, 73, 131, 266)
ALTERNATE = 0x9ADB


def initial(bits):
    p, q, c = _triple(bits)
    return _bits(1-p, 1-q, 0, q, c, 1-p, q, 0, 0, 1-c, p)


def verify():
    """Both prefixes recover the ordinary packet with an arbitrary eastern suffix."""
    for word in (PACKET, ALTERNATE):
        project((1, 57, 0xB43A3761B3 | word << 41), (130, 16, PACKET))


def _reference(bits, trial, count):
    tape = initial(bits)
    for k in range(count):
        if k == 19 and trial == "head":
            tape = str(1-int(tape[0]))+tape[1:]
        if k == 19 and trial == "slot":
            assert tape in ("0", "01")
            tape = "01" if tape == "0" else "0"
        if k == 20 and trial == "decision":
            assert tape in ("", "1")
            tape = "" if tape else "1"
        yield tape
        if not tape:
            return
        tape = tape[1:] + (PROGRAM.rules[k % 3] if tape[0] == "1" else "")


def _read(k, row):
    """Read fixed slots on the current row, independent of all earlier readings."""
    def g(i):
        return int(row[abs(i)]) ^ (i < 0)

    def slot(i, j):
        return str(g(j)) if g(i) else ""

    if k < 11:
        p, q, c, z = map(g, WIRES[k])
        original = _bits(1-p, 1-q, z, q, c, 1-p, q, z, z, 1-c, p)
        cells = ((0, 1-p, z), (1, 1-q, 1-z), (3, q, z), (4, c, 1-z),
                 (5, 1-p, z), (5, 1-p, 1-z), (6, q, z), (9, 1-c, z))
        return original[k:]+"".join(str(v) for j, present, v in cells if j < k and present)
    if k == 11:
        return (slot(-40, 40)+_bits(g(56), g(-57))+slot(-40, -46)
                +str(g(-51))+slot(-56, 40))
    if k == 12:
        return (slot(-39, 40)+slot(37, -45)+slot(45, -58)
                +_bits(g(-47), g(47))+slot(-41, -43))
    if k == 13:
        return slot(-42, -43)+slot(36, 43)+_bits(g(-43), g(42))+slot(49, 40)
    if k == 14:
        return slot(42, -39)+slot(-47, 39)+row[45]+slot(51, -45)+slot(36, -48)
    if k == 15:
        return slot(48, 40)+row[64]+slot(-62, 38)+str(g(-46))+slot(46, 40)
    if k == 16:
        return slot(-39, -40)+row[40]+slot(-40, 41)+slot(-32, 43)
    if k == 17:
        return str(g(-39))+slot(-30, 40)
    if k == 18:
        return slot(35, 38)+row[33]+slot(-33, 37)
    if k == 19:
        return str(g(-17))+slot(29, 1)
    if k == 20:
        return slot(26, 26)+(slot(-15, 1) if g(-74) else "")
    if k == 21:
        return slot(28, 28)+row[:2]
    if k == 22:
        return slot(27, 2)+row[0]+slot(27, 2)
    if k == 23:
        return row[0]+slot(26, -26)
    if k == 24:
        return (slot(-51, 51) if g(18) else "")+row[0]+row[2]
    if k == 25:
        return (slot(-52, 52) if g(12) else "")+row[3]
    return slot(-1, 1)+row[0]


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    flips: tuple[tuple[int, int], ...]
    raw: tuple[int, int, int, int]
    empty: int | None
    packet: int | None
    launch: int | None
    contact: int | None
    alarm: int | None


def replay(bits, trial="ordinary", distance=1, rounds=6, backend="auto", east=None):
    """Observe one orbit, with an optional single change on the evolved row."""
    if trial not in TRIALS or rounds < 1:
        raise ValueError("unknown trial or nonpositive round count")
    p, q, c = _triple(bits)
    f = 1-p*q
    if trial == "slot" and not f:
        raise ValueError("the slot test requires a generated zero")
    field = encode(bits, distance, east)
    b = 533*distance
    flips = {"ordinary": (), "head": ((53, b-22),), "slot": ((56, b-11),),
             "decision": ((64, b-14),)}[trial]
    requests = [(t, b-40, 75) for t in DATES]
    for n in range(rounds):
        requests.extend((t+13*n, b-42, 2) for t in (270, 272, 273))
    horizon = max(1677*distance+430, requests[-1][0]+100)
    monitor = [(i, -3, 5) for i in range(horizon+1)]
    inlet = [(i, b-41, 17) for i in range(561)]
    source = (53, b-22, 1)
    relay = [(i, b-82, 17) for i in range(280)]
    windows = sorted(requests+monitor+inlet+relay+[source])
    runner, views = sample(field, windows, backend, flips=flips)
    data = dict(zip(windows, views))

    # Samples at a flip date precede the change. Only the same-tick slot
    # and decision readings need to receive the new raw bit here.
    for t, j in flips:
        if t in DATES:
            w = requests[DATES.index(t)]
            i = j-(b-40)
            data[w] = data[w][:i]+str(1-int(data[w][i]))+data[w][i+1:]
    raw = tuple(map(int, (data[source], data[requests[19]][17],
                          data[requests[19]][29], data[requests[20]][26])))
    head = f ^ (trial == "head")
    pending = f*c ^ (trial == "slot")
    decision = (head & (1-pending)) ^ (trial == "decision")
    assert raw == (f, head, pending, 1-decision)
    commands = []
    for k, window in enumerate(requests):
        tape = _read(k, data[window])
        commands.append((window[0], tape))
        if not tape:
            break
    assert [z for _, z in commands] == list(_reference(bits, trial, len(requests)))
    empty = None if commands[-1][1] else len(commands)-1
    launch = next((i for i, w in enumerate(inlet) if data[w][:2] == "01"), None)
    transfer = next((i for i, w in enumerate(relay) if data[w][:2] == "01"), None)
    contact = next((i for i, w in enumerate(monitor) if data[w][3:] == "01"), None)
    column = "".join(data[w][0] for w in monitor)
    first = column.find("1001")
    alarm = None if first < 0 else first+3
    packet = None if launch is None else int(data[inlet[launch]][1:][::-1], 2)
    if decision:
        delay = 13 if (trial == "decision" and not f) else 0
        assert empty == 20
        assert launch == 129+delay and transfer == 258+delay
        assert packet == (ALTERNATE if trial == "slot" and bits == "001" else PACKET)
        assert int(data[relay[transfer]][1:][::-1], 2) == PACKET
        assert (contact, alarm) == (1677*distance+delay, 1677*distance+delay+8)
    else:
        assert empty is None and launch is None and transfer is None
        assert contact is None and alarm is None
    return Trace(runner, tuple(commands), flips, raw, empty, packet, launch, contact, alarm)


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
    packet = None if result.packet is None else hex(result.packet)
    print(f"{result.runner}  raw {result.raw}  flips {result.flips}  empty {result.empty}  "
          f"packet {packet}  launch {result.launch}  contact {result.contact}  alarm {result.alarm}")
