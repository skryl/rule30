"""Replay the eight-rule source and a small physical two-input contact.

Full Track ranks use symbolic quarter-period classes. The last demonstration
executes literal Rule 30 at rank four on an independent two-cell clock.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.watch_head_canal.welcome.watch_head_canal_welcome import EXE, replay
from research.watch_head_canal.solo.watch_head_canal_solo import walk

SCALE = 1 << 96
LAYOUT = {2: (30, 10), 4: (20, 8), 6: (10, 10)}


def body(tape):
    return sum((4+2*int(b)) << (3*i) for i, b in enumerate(tape))


def tip(tape):
    return int(tape[0]) if tape else 0


def rotation(a, b):
    return (0 if b else 3) if a else (1 if b else 2)


@dataclass(frozen=True)
class Position:
    k: int

    @property
    def layout(self):
        return LAYOUT.get(self.k % 8, (1, 0))

    @property
    def rank(self):
        return 3*(self.k+self.layout[0])+1

    @property
    def unit(self):
        return 1 << (3*self.layout[0])

    def pointer(self, n):
        d, goal = self.layout
        return (1 << (3*(d-goal+n))) % (2*self.unit) if n else 0

    def low(self, n, bit, turn):
        return 4*SCALE+1+self.unit*(turn+bit)+self.pointer(n)

    def age(self, tape, turn):
        return (self.low(len(tape), tip(tape), turn)+SCALE*body(tape)) << (3*self.k)

    def contact(self, tape):
        """Exact for every rotation. Return None outside these quarter classes."""
        result = set()
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
            z = self.age(tape, rotation(a, b))-(1 << (3*self.k))
            count, rem = divmod(z, 1 << (self.rank-1))
            if rem:
                return None
            result.add((a, b, 1-a, 1-b)[count % 4])
        if len(result) != 1:
            raise AssertionError(("ambiguous calibration", self.k, tape))
        return result.pop()

    def delay(self, n, bit, second, written, turn, following):
        """Only two read bits and the current length, no surviving suffix."""
        next_head = tip(written) if n == 1 else second
        other = Position(self.k+1)
        fee = (8*other.low(n-1+len(written), next_head, following)
               - self.low(n, bit, turn) - SCALE*(4+2*bit))
        return (fee+SCALE*(body(written) << (3*n))) << (3*self.k)


def visits(pattern, word, count):
    """Execute each raw command and cross-check a changing test calibration."""
    if not pattern or count < 0:
        raise ValueError("need a nonempty payload and nonnegative command count")
    program = track(pattern).program
    for k, (phase, tape) in enumerate(program.states(encode(word), count)):
        pos = Position(k)
        if tape:
            written = program.rules[phase] if tip(tape) else ""
            delay = pos.delay(len(tape), tip(tape), tip(tape[1:]), written, k % 4, (k+1) % 4)
            expected = Position(k+1).age(tape[1:]+written, (k+1) % 4)
            if phase != k % 8 or delay <= 0 or pos.age(tape, k % 4)+delay != expected:
                raise AssertionError(("wrong visit", k, tape))
        yield k, tape, pos.rank, pos.contact(tape)


def fixture(backend="auto"):
    """Independent physical contact. Each experiment has one preset receiver."""
    rank = 4
    seed = 3 << 127
    i = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    z = seed >> i
    u = 1 << (rank-1)
    turn = rotation(walk(z, 1) & 1, walk(z, 1+u) & 1)
    for b in (0, 1):
        for tail in (0, 1):
            t = 1+u*(turn+b+tail)
            observation = replay(z, t, backend=backend)
            if (observation[1] is not None) != bool(b and tail):
                raise AssertionError((b, tail, t, observation))
            yield b, tail, t, observation


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = arg.parse_args()
    print("Raw Track commands, symbolic contact from all four phase classes")
    for word in ("00000", "00100"):
        path = list(visits("00100", word, 300))
        print(word, "confirmed low (command, rank)", [(k, r) for k, _, r, b in path if b == 0],
              "short residue", [k for k, _, _, b in path if b is None])
    if not EXE.is_file():
        arg.error("run make orbit_fast")
    print("Independent Rule 30 receiver fixture, rank 4")
    print("head, tail, strobe, (engine, first 00000, regenerated 01, site-zero alarm)")
    for row in fixture(args.backend):
        print(*row)


if __name__ == "__main__":
    main()
