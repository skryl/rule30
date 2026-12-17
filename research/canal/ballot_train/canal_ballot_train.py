"""Read and optionally veto a regenerated cyclic-tag tape at stationary sites."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.canal.ballot_gate.canal_ballot_gate import _early, _later, _pair, encode, reference
from research.canal.ballot_screen.canal_ballot_screen import project
from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, SAFE, tick

WORD = 0x5D966F26A341940ADB
FIRST = 0x1CDA4034B24425334DAE713F683F2B4D
SECOND = 0x17811B8E6BC5345CAC8DE7EDE719C


def verify():
    """Check a whole crossing and the two vetoes, allowing arbitrary incoming bits."""
    low = sum((COLUMNS[40-i] >> 11 & 1) << i for i in range(41))
    source = 1, 113, low | (WORD << 41)
    first = 101, 85, FIRST >> 41
    second = 124, 72, SECOND >> 41
    project(source, first)
    project(first, second)
    project(first, (130, 72, WORD))
    edit = 63, 126, FIRST ^ (1 << 49)
    project(edit, (86, 44, 0xDE7EDE719C))
    project(edit, (347, 11, 0x1A7))
    project((86, 113, SECOND ^ (1 << 43)), (282, 11, 0x1A7))
    allowed = SAFE
    for phase in range(7):
        clock = COLUMNS[0] >> phase & 1
        allowed = {tick(z | a << 11, clock) % 2048 for z in allowed for a in (0, 1)}
    assert 0x1A7 in allowed


@dataclass(frozen=True)
class Trace:
    runner: str
    commands: tuple[tuple[int, str], ...]
    probes: tuple[int, int]
    words: tuple[int, ...]
    contact: int | None
    alarm: int | None


def replay(bits, distance=1, switches="00", steps=20, backend="auto"):
    """Use at most one diagnostic flip, in a fresh copy of the same field."""
    if distance < 1 or steps < 11:
        raise ValueError("use a positive distance and at least eleven commands")
    u, v = _pair(switches)
    if u and v:
        raise ValueError("the two vetoes are independent single-edit trials")
    x = encode(bits, distance)
    d, lead = 533*distance, 1677*distance
    flips = [(lead+63, 50)]*u + [(lead+86, 44)]*v
    horizon = lead+max(600, 216+13*steps)
    boot = [(k, d+50, 10) for k in range(8)]
    fronts = [(lead+63, 1, 126), (lead+86, 1, 113)]
    train = [(479+129*k, d-81-41*k, 72) for k in range(13*distance-1)
             if not flips or 479+129*k < flips[0][0]]
    monitor = [(t, -7, 19) for t in range(horizon+1)]
    windows = sorted(boot+fronts+train+monitor)
    runner, views = sample(x, windows, backend, flips=flips)
    data = dict(zip(windows, views))
    probes = tuple(int(data[w][j]) for w, j in zip(fronts, (49, 43)))
    words = tuple(int(data[w][::-1], 2) for w in train)
    if bits == "11":
        assert all(z == WORD for z in words)
        assert int(data[fronts[0]][::-1], 2) == FIRST
        if not u:
            assert int(data[fronts[1]][::-1], 2) == SECOND
        if flips:
            lock = lead+(347 if u else 282)
            assert int(data[monitor[lock]][8:][::-1], 2) == 0x1A7
    first, second = (data[w] for w in fronts)

    commands = [(k, _early(k, data[w])) for k, w in enumerate(boot)]
    # sample() returns the row immediately before an edit on the same tick.
    pair8 = probes[0] ^ u
    solo9 = probes[1] ^ v
    commands += [(lead+63, (first[48] if pair8 else "")+first[46]),
                 (lead+86, ("" if solo9 else second[42])+second[39])]
    for k in range(10, steps+1):
        j, r = divmod(k-8, 3)
        date = lead+216+13*j+(0, 5, 12)[r]
        tape = _later(k, data[monitor[date]][:9])
        commands.append((date, tape))
        if not tape:
            break
    assert [w for _, w in commands] == list(reference(bits, switches, steps))
    column = "".join(data[w][4] for w in monitor)
    start = column.find("1001")
    alarm = None if start < 0 else start+3
    contact = next((t for t, w in enumerate(monitor) if data[w][7:9] == "01"), None)
    if commands[-1][1]:
        assert alarm is None and contact is None
    else:
        assert alarm == commands[-1][0] and contact == alarm-8
    return Trace(runner, tuple(commands), probes, words, contact, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="first two symbols of the initial tape pq1")
    parser.add_argument("--distance", type=int, default=1, help="number of periods east")
    parser.add_argument("--switches", choices=("00", "10", "01"), default="00")
    parser.add_argument("--steps", type=int, default=20)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    verify()
    result = replay(**vars(args))
    for index, (date, tape) in enumerate(result.commands):
        print(f"{index:3}  tick {date:6}  {tape or 'ε'}")
    print(f"{result.runner}  stationary bits before edits {result.probes}  "
          f"01 at 0 {result.contact}  1001 at −3 ends {result.alarm}")
