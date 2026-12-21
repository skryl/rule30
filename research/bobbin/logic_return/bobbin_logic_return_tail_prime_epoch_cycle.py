"""Growing cycles of distinct Rule 30 suffix operations on one finite patch.

Level k uses N=2^(k+1) phases and N+1 ticks per command. The controller
cycles in a prescribed order. A single literal bit selects the opposite
phase at the same delay. A comparison of two starts always uses separate
unmodified physical rows.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.grid_revisit.grid_revisit_visit_dispatch import unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def _row(raw):
    bits = f"{raw:b}"
    return Row(bits, 1-len(bits))


def _window(t, width):
    return t, t-width+1, width


@dataclass(frozen=True)
class Cycle:
    seed: int
    ray: int
    phases: tuple[int, ...]
    trits: str

    @property
    def size(self):
        return len(self.phases)

    @property
    def duration(self):
        return self.size+1

    def header(self, i):
        return self.phases[i % self.size]

    def code(self, i):
        start = i % self.size
        return (self.trits*2)[start:start+self.duration]

    def install(self, i, data):
        if data < 0:
            raise ValueError("expected unsigned data")
        return _row((data << (self.ray+1)) | self.header(i))


def discover(seed, k, *, backend="auto"):
    """Find the rightmost difference and read two controller periods."""
    if seed < 1 or k < 0:
        raise ValueError("need a nonempty finite patch and nonnegative level")
    n = 1 << (k+1)
    row = _row(seed)
    bound = seed.bit_length()+n
    _, (image,) = sample(row, [_window(n//2, bound)], backend)
    diff = int(image, 2) ^ seed
    if not diff:
        raise AssertionError("missing front")
    ray = (diff & -diff).bit_length()-1
    _, images = sample(row, [_window(t, ray+1) for t in range(2*n)], backend)
    raw = tuple(int(image, 2) for image in images)
    phases = raw[:n]
    if phases != raw[n:] or len(set(phases)) != n:
        raise AssertionError("wrong controller period")
    if any(x ^ raw[i+n//2] != 1 << ray for i, x in enumerate(phases)):
        raise AssertionError("the opposite phase is not a single raw flip")
    trits = "".join("2" if x >> ray else str(((x << 1) >> ray) & 1)
                    for x in phases)
    result = Cycle(seed, ray, phases, trits)
    if len({result.code(i) for i in range(n)}) != n:
        raise AssertionError("controller histories collide")
    return result


def replay(cycle, *, phase=0, data=None, width=32, commands=None, backend="auto"):
    """Verify both the phase and register after every complete command.

    With default phase and data the initial row is always the original
    patch. The level changes only which moving windows are sampled.
    """
    if data is None:
        if phase:
            raise ValueError("specify data when installing a different phase")
        data = cycle.seed >> (cycle.ray+1)
    if commands is None:
        commands = cycle.size
    if width < 1 or commands < 1 or not 0 <= data < 1 << width:
        raise ValueError("invalid data, width or duration")
    row = cycle.install(phase, data)
    windows = [_window(i*cycle.duration, cycle.ray+1+width) for i in range(commands+1)]
    engine, images = sample(row, windows, backend)
    regs = []
    for i, image in enumerate(images):
        got, header = divmod(int(image, 2), 1 << (cycle.ray+1))
        if header != cycle.header(phase+i) or got != data:
            raise AssertionError(("incorrect command", phase+i))
        regs.append(got)
        data = feed(data, cycle.code(phase+i)) % (1 << width)
    return engine, tuple(regs)


def witness(cycle, a, b, *, backend="auto"):
    """A finite common operand distinguishing two actual commands.

    Undo their common initial trits on zeros. The first different
    trit's outer bit then survives to the terminal row. There are
    no changes to either row after initialization.
    """
    u, v = cycle.code(a), cycle.code(b)
    if u == v:
        raise ValueError("two different phases required")
    j = next(i for i, (c, d) in enumerate(zip(u, v)) if c != d)
    width = 2*cycle.duration
    init = unscan(u[:j], 0, width)
    i = 2*(cycle.duration-j) - (1 if "2" in (u[j], v[j]) else 2)
    x, y = (replay(cycle, phase=t, data=init, width=width, commands=1,
                   backend=backend)[1][-1] for t in (a, b))
    if (x ^ y) >> i != 1:
        raise AssertionError("first trit did not survive at the outer edge")
    return init, i


def opposite(cycle, phase, *, backend="auto"):
    """The single controller bit is visible both immediately and after a command."""
    r, t = cycle.ray, cycle.duration
    outputs = []
    for i in (phase, phase+cycle.size//2):
        row = cycle.install(i, 0)
        _, (early, final) = sample(row, [(1, 1-(r+2), 1),
                                        (t, t-(r+1)-(2*t-1), 1)], backend)
        if early != final or int(final) != cycle.header(i) >> r:
            raise AssertionError("wrong literal response")
        outputs.append(int(final))
    if outputs[0] == outputs[1]:
        raise AssertionError("opposite phase failed to switch output")
    return tuple(outputs)


def controlled(cycle, phase, a, b, *, extra=0, backend="auto"):
    """The tick after one command writes b XOR (c AND NOT a).

    The controller ends in bit c. There are twice the duration in
    blank cells, then operands a, b, then an unrestricted suffix.
    """
    if a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("need two bits and an unsigned suffix")
    d, r = cycle.duration, cycle.ray
    data = (a | (b << 1) | (extra << 2)) << (2*d)
    row = cycle.install(phase, data)
    target = r+2*d+2
    _, (first, second) = sample(row, [(d, d-target, 3),
                                     (d+1, d+1-target, 1)], backend)
    c = cycle.header(phase) >> r
    if first != f"{b ^ a}{a}{c}" or int(second) != b ^ (c & (1-a)):
        raise AssertionError("incorrect controlled write")
    return int(second)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=185)
    parser.add_argument("--level", type=int, default=5)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true", help="test every pair of phases")
    args = parser.parse_args()
    c = discover(args.seed, args.level, backend=args.backend)
    name, run = replay(c, backend=args.backend)
    print(name, "last controller ray", c.ray, "commands", c.size, "duration", c.duration)
    print("boundary trits", c.trits)
    print("opposite outputs", opposite(c, 0, backend=args.backend))
    print("adjacent witness", witness(c, 0, 1, backend=args.backend))
    if args.all:
        for a in range(c.size):
            opposite(c, a, backend=args.backend)
            for u in (0, 1):
                for v in (0, 1):
                    controlled(c, a, u, v, extra=57, backend=args.backend)
            for b in range(a):
                witness(c, a, b, backend=args.backend)
        print(c.size*(c.size-1)//2, "pairs verified")
