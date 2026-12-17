"""Fresh dyadic taps after a genuine generated head reaches the latch.

Only the eastern 128 moving rays are needed for this check. All taps
come from physical snapshots. The public and stationary deadlines are
calculated for comparison. The alarm itself is covered by the Lean proof.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from subprocess import Popen, PIPE

from research.compass.tally.compass_tally import evolve
from research.flare.pin.flare_pin import KEY, bit, step
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.penta.chorus.penta_chorus import contact, deadline
from research.penta.veil.penta_veil import Cell, Q, Rays, compile_row, fit, observe
from research.general.rule30.rule30 import Program


PROGRAM = Program(("1",))
DEPTH = 125
TAP = -25
PATH = REPO_ROOT.joinpath("queue_veto_carry")


def appointment():
    """First generated head of a one-bit self-replicating queue."""
    old = list(islice(observe(PROGRAM, Rays(compile_row("1"))), 3))
    t = old[-1].head.tick//Q.P
    if old[-1].head.ray != TAP or old[-1].head.bit != 1:
        raise AssertionError("bad selected command")
    base = 2 * 8**4
    u = base + t % 32
    time = Q.P*next(u+32*i for i in range(13) if (u+32*i) % 13 == 0)+1
    horizon = Q.P*(base+13*32)+1
    return time, contact(horizon, time)+279, deadline(horizon)


def start(time, backend="auto"):
    """Retain precisely the suffix used by the fresh moving searches."""
    z = evolve(int(Q.header[::-1], 2) << -TAP, Q.P*fit("1"))
    u = z
    pairs = []
    for _ in range(time):
        pairs.append(u & 3)
        u = step(u)
    n = DEPTH+TAP-len(KEY)
    face = "".join(str(bit(83-n+i)) for i in range(n))+KEY
    stock = preload(face, time, pairs, backend)
    raw = int(stock[::-1], 2) | (z << len(stock))
    if raw.bit_length() != 128:
        raise AssertionError("wrong eastern edge")
    return step(raw)


class Walker:
    def __init__(self, data, time, runner):
        self.initial = self.current = data
        self.age = 0
        self.taps = []
        self.pin = time-1
        self.packet = None
        self.runner = runner
        if runner:
            self.send(f"{data % 2**64} {data >> 64}")

    def send(self, line):
        self.runner.stdin.write(line+"\n")
        self.runner.stdin.flush()

    def jump(self, t):
        if t < self.age:
            raise AssertionError("time reversal")
        if self.packet is None and self.age < self.pin <= t:
            self.advance(self.pin)
            self.packet = self.current >> (DEPTH+TAP-len(KEY)) & 1023
        self.advance(t)

    def advance(self, t):
        if self.runner:
            self.send(str(t))
            lo, hi = map(int, self.runner.stdout.readline().split())
            self.current = lo | (hi << 64)
        else:
            self.current = evolve(self.current, t-self.age)
        self.age = t

    def __call__(self, time, rank):
        tick = Q.P*time
        while (Q.P << len(self.taps)) <= tick:
            self.jump(Q.P << len(self.taps))
            delta = self.current ^ self.initial
            if not delta:
                raise ValueError("tap outside retained window")
            self.taps.append(delta.bit_length()-1-DEPTH)
        self.jump(tick)
        ray = -9 if tick == rank == 0 else self.taps[rank]
        return Cell(tick, tick+ray, self.current >> (DEPTH+ray) & 1)


@dataclass(frozen=True)
class Check:
    contact: int
    deadline: int
    last: int
    previous_mask: int
    next_mask: int
    taps: tuple[int, ...]


def check(n, runner=None, backend="auto"):
    t, _, d = appointment()
    x = Walker(start(t, backend), t, runner)
    stream = observe(PROGRAM, x)
    if next(stream).head.bit != 1:
        raise AssertionError("bad boot")
    earlier = None
    for k in range(n+1):
        move = next(stream)
        if move.head.bit != 1 or move.written != "1" or len(move.keys) != 1:
            raise AssertionError(("bad head", k))
        if earlier and not (earlier.ray == move.head.ray and earlier.tick < move.head.tick):
            raise AssertionError(("missing write", k))
        previous_mask = earlier.tick+1 if earlier else 0
        earlier = move.keys[0]
        if k == 1 and not (move.head.tick+1 < t and (t-1-move.head.tick) % (32*Q.P) == 0):
            raise AssertionError("bad retry")
    x.jump(max(x.age, t-1))
    if x.packet != int((KEY+"1")[::-1], 2):
        raise AssertionError("wrong pin")
    taps = tuple(x.taps)
    if taps[:5] != (-9, -15, -16, -24, -25) or any(a <= b for a, b in zip(taps, taps[1:])):
        raise AssertionError("bad retained taps")
    return Check(t, d, move.head.tick+1, previous_mask, earlier.tick+1, taps)


def replay(n=3, native=False, backend="auto", runner_path=PATH):
    if not 1 <= n <= 7:
        raise ValueError("choose a command from 1 through 7")
    if not native:
        return check(n, backend=backend)
    with Popen([runner_path], stdin=PIPE, stdout=PIPE, text=True) as child:
        result = check(n, child, backend)
    if child.returncode:
        raise AssertionError("failed native check")
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, nargs="?", const=PATH)
    parser.add_argument("--last", type=int, default=3)
    args = parser.parse_args()
    print(replay(args.last, bool(args.native), runner_path=args.native))
