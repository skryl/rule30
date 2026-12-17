"""Follow adjacent westbound highs from successive Queue strobes.

The deciding interface gets the table dimensions, a fixed header window
and two adjacent cells per westward step. Echo bookmarks may revisit
earlier paths. No queue contents or launch times enter its decisions.
The optional native strip driver only speeds up raw Rule 30 evolution.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from subprocess import run

from research.compass_queue.overview.compass_queue import header, launch
from research.compass_queue.echo.compass_queue_echo import Echo
from research.compass.siren.compass_siren import FLAG
from research.compass.tally.compass_tally import Board, evolve, period
from research.general.rule30.rule30 import Program


def strip(initial, stride, count, runner=None):
    """The high end is blank beyond bit 127. Include the initial row."""
    if not 0 <= initial < 1 << 128 or stride <= 0 or count < 0:
        raise ValueError("invalid strip, stride or count")
    rows = [initial]
    if runner is None:
        for _ in range(count):
            rows.append(evolve(rows[-1], stride))
    else:
        hi, lo = divmod(initial, 1 << 64)
        result = run([runner], input=f"{hi} {lo} {stride} {count}\n",
                     text=True, capture_output=True, check=True)
        for line in result.stdout.splitlines():
            hi, lo = map(int, line.split())
            rows.append(hi << 64 | lo)
        if len(rows) != count+1:
            raise RuntimeError("incomplete native strip")
    return rows


def path(x, origin):
    """High pair at tick u, right then left. Source is ray -2."""
    for u in range(1, (origin-2)//2+1):
        x ^= (x >> 1) | (x >> 2)
        i = origin-2-2*u
        yield (x >> (i+1)) & 1
        yield (x >> i) & 1


class Diagram:
    """Exact strobe suffixes, clipped to 128 rays with a blank east tail."""

    def __init__(self, data_length, initial, count, runner=None):
        self.d = data_length
        self.origin = 126-data_length
        self.stride = 16*period(self.d)
        self.rows = strip(initial, self.stride, count, runner)
        self.cuts = {}

    @classmethod
    def queue(cls, program, word, count, runner=None):
        board = Board(0, header(program))
        d = len(board.data)
        if d > 120:
            raise ValueError("header exceeds strip")
        seed = int(board.header[::-1], 2) << (126-d)
        initial = evolve(seed, board.P*launch(0, word)+1)
        return cls(d, initial, count, runner)

    def sample_header(self, head):
        k, u = divmod(head.tick, self.stride)
        if u != 2*period(self.d)-1 or not 1 <= head.ray <= self.d:
            raise ValueError("outside the fixed header window")
        return (evolve(self.rows[k], u) >> (self.origin+head.ray)) & 1

    def cut(self, tick):
        """First missing high among the outgoing samples, indexed from 1."""
        k, r = divmod(tick, self.stride)
        if r:
            raise ValueError("pulse must start at a strobe")
        if k not in self.cuts:
            x = self.rows[k]
            for d, bit in enumerate(path(x, self.origin), 1):
                if not bit:
                    self.cuts[k] = d
                    break
            else:
                raise ValueError("no cut in retained strip")
        return self.cuts[k]

    def verify(self):
        """Check all measured cuts independently on the actual strobe rows."""
        for k, d in self.cuts.items():
            x = self.rows[k]
            i = self.origin-2
            if not (x >> i) & 1 or i-(x % (1 << i)).bit_length()+1 != d:
                raise AssertionError(("cut mismatch", k, d))


@dataclass(frozen=True)
class Reading:
    launch: int
    records: tuple[int, ...]
    signal: bool


class Receiver(Echo):
    def __init__(self, size, diagram):
        super().__init__(diagram.sample_header, size, diagram.d)
        self.cut = diagram.cut

    def deeper(self, a, b):
        return self.cut(a.tick) < self.cut(b.tick)

    def listen(self):
        """Three strict records. Only the tick residue decides the signal."""
        base = self.start
        times = []
        for _ in range(3):
            base = self.later(base, base)
            times.append(base.tick-self.start.tick)
        return Reading(self.start.tick, tuple(times), times[-1] % 7 in (3, 5, 6))

    def visits(self, limit):
        for i in range(limit):
            a = self.listen()
            yield a
            if a.signal or i+1 == limit or self.observe().target is None:
                return


@dataclass(frozen=True)
class Trial:
    visits: tuple[Reading, ...]
    flip: tuple[int, int]
    crossing: tuple[int, int]
    altered: Reading
    checked_cuts: int


def generated(runner):
    """Actual one-rule Queue. A lone 1 generates 0110, whose 11 must fire.

    Simulate one strip from the installed row, then an independent branch
    with just one changed bit on the first firing launch. The launch times
    are recovered by Echo before any source-side validation.
    """
    program = Program((FLAG,))
    grid = Diagram.queue(program, "1", 24600, runner)
    rx = Receiver(1, grid)
    rows = tuple(rx.visits(8))
    if len(rows) != 3 or not rows[-1].signal:
        raise AssertionError("expected the generated pair at the third visit")
    s = grid.stride
    expected = tuple((launch(3*i, w)-launch(0, "1"))*s
                     for i, (_, w) in enumerate(program.states("1", 2)))
    if tuple(row.launch for row in rows) != expected:
        raise AssertionError("incorrect authenticated dates")

    # Diagnostic only. Tap 10 is calibrated by the prior 2^10 strobe.
    t = rows[-1].launch
    d = grid.cut(s*((1 << 10)-launch(0, "1")))
    ray = -2-d
    altered = grid.rows[t//s] ^ (1 << (grid.origin+ray))
    branch = Diagram(grid.d, altered, 1600, runner)
    other = Receiver(1, branch).listen()
    if other.signal or other.records[-1] != 25*64*s:
        raise AssertionError("single live edit did not suppress the signal")

    lag = 9*64*s
    u = (d+1)//2
    raw = tuple(path(grid.rows[(t+lag)//s], grid.origin))[d-1]
    changed = tuple(path(branch.rows[lag//s], branch.origin))[d-1]
    if (raw, changed) != (1, 0):
        raise AssertionError("missing causal crossing change")
    grid.verify()
    branch.verify()
    return Trial(rows, (t, t+ray), (t+lag+u, t+lag+ray+u), other,
                 len(grid.cuts)+len(branch.cuts))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--runner", required=True, help="compiled native/compass_siren_wake.cpp")
    args = parser.parse_args()
    trial = generated(args.runner)
    for event in trial.visits:
        print(event)
    print("edit at", trial.flip, "changes 1 to 0 at", trial.crossing)
    print("edited branch", trial.altered)
    print("checked cuts", trial.checked_cuts)
