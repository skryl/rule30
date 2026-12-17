"""A Rule 30 enable computed one cell east of the receiver's data."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.pulse110.forward_loom_braid_pulse110 import station, transition
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

SEND, RECEIVE = 58916353, 1048514347
PACKET = {"111": "000", "001": "000", "010": "111", "000": "001"}


def board(laps, *, start="111", target="", east="", right="0", backend="auto"):
    """Repeat the same command pair. Only the three starting cells encode data."""
    if start not in PACKET or laps < 0:
        raise ValueError("start in 111, 001, 010 or 000, and use nonnegative laps")
    y = 0
    for _ in range(laps):
        y = _evolve((y << 26) | SEND, 17)
        y = _evolve((y << 31) | RECEIVE, 22)
    tape = binary(target)
    if laps:
        tape = preload(tape+word(y, 57*laps), 39*laps, (0,), backend)
    return Row(tape+station(start)+binary(east), -len(tape), right=right)


@dataclass(frozen=True)
class Lap:
    tick: int
    origin: int
    state: str
    packet: str
    wire: int
    used: int
    result: str


@dataclass(frozen=True)
class Trace:
    backend: str
    laps: tuple[Lap, ...]
    alarms: tuple[int, ...]


def point(t):
    return 1-6*t//13


def replay(laps=8, *, start="111", flip=(), target="", east="", right="0", backend="auto"):
    """Optionally flip the enable cell at t=39*k+17, x=−18*k−1 on selected laps."""
    row = board(laps, start=start, target=target, east=east, right=right, backend=backend)
    flip = set(flip)
    if not flip.issubset(range(laps)):
        raise ValueError("each flip must name a lap")
    changes = [(39*k+17, -18*k-1) for k in sorted(flip)]
    probes = [(t, point(t), 4) for t in range(39*laps+5)]
    checks = [(39*k, -18*k-26, 34) for k in range(laps)]
    receivers = [(39*k+17, -18*k-40, 40) for k in range(laps)]
    final = (39*laps, -18*laps-len(target), len(target)+8)
    windows = sorted(probes+checks+receivers+[final])
    name, samples = sample(row, windows, backend=backend, flips=changes)
    cells = dict(zip(windows, samples, strict=True))
    state = start
    turns = []
    for k in range(laps):
        if cells[checks[k]] != word(SEND, 26)+station(state):
            raise AssertionError(("source", k))
        received = cells[receivers[k]]
        packet = PACKET[state]
        if received[:-1] != word(RECEIVE, 31)+station(packet):
            raise AssertionError(("receiver", k))
        wire = int(received[-1])
        if packet == "000" and wire != int(state == "111"):
            raise AssertionError(("wire", k))
        actual = wire ^ int(k in flip)
        result = transition(packet, actual)
        turns.append(Lap(39*k, -18*k, state, packet, wire, actual, result))
        state = result
    if cells[final] != target+station(state):
        raise AssertionError("final state or western continuation")
    raw = [cells[w] for w in probes]
    marks = tuple(t for t in range(39*laps)
                  if all(raw[t+i][point(t)-point(t+i)] == "0" for i in range(6)))
    if not flip:
        expected = tuple(r.tick+17 for r in turns if r.packet[1] == r.result[1] == "0")
        if marks != expected:
            raise AssertionError(("alarm", marks, expected))
    return Trace(name, tuple(turns), marks)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("laps", type=int, nargs="?", default=4)
    parser.add_argument("--start", default="111")
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    print(replay(args.laps, start=args.start, flip=args.flip))


if __name__ == "__main__":
    main()
