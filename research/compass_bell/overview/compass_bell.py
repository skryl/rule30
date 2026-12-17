"""A physical AND at the launches of an arbitrary marked cyclic tag table.

The observer chooses the launches. A continuously armed gate also fires
between instructions. All physical replays below use unedited Rule 30.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.ring import compass_ring as ring
from research.compass.span.compass_span import width
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary
from research.watch_head.pilot.watch_head_pilot import BASE, P, seed


@dataclass(frozen=True)
class Target:
    program: Program
    mark: int
    padding: int | None = None

    def __post_init__(self):
        if not 0 <= self.mark < self.size:
            raise ValueError("mark outside program")
        least = max(2, max(map(len, self.program.rules)))
        if self.padding is None:
            object.__setattr__(self, "padding", least)
        elif self.padding < least:
            raise ValueError("padding too small")

    @property
    def size(self):
        return len(self.program.rules)

    def armed(self, j):
        return j % self.size == self.mark


def encode_program(p):
    def unary(n):
        return "0"*n+"1"

    data = unary(p.size)+unary(p.mark)+unary(p.padding)
    data += "".join("".join("1"+b for b in v)+"0" for v in p.program.rules)
    return int("1"+data[::-1], 2)-1


def decode_program(z):
    """Inverse on installed payloads, rejecting malformed manual inputs."""
    if z < 0:
        raise ValueError("negative program")
    data = bin(z+1)[3:][::-1]
    fields = []
    for _ in range(3):
        zeros, end, data = data.partition("1")
        if not end:
            raise ValueError("truncated header")
        fields.append(len(zeros))
    size, mark, padding = fields
    rules, pos = [], 0
    for _ in range(size):
        rule = []
        while data[pos:pos+1] == "1":
            if pos+1 >= len(data):
                raise ValueError("truncated bit")
            rule.append(data[pos+1])
            pos += 2
        if pos == len(data):
            raise ValueError("missing delimiter")
        pos += 1
        rules.append("".join(rule))
    if pos != len(data):
        raise ValueError("trailing data")
    return Target(Program(tuple(rules)), mark, padding)


def charge(p, j, bit):
    n = ((3, 25), (9, 23))[p.armed(j)][int(bit)]
    return 26-n if j % 2 else n


def preview(p, j, word):
    return 13+charge(p, j, word[0]) if word else 0


def body(p, z, j, word):
    n = 12+26*z
    extra = 0
    for i in reversed(range(len(binary(word)))):
        d = charge(p, j+i, word[i])
        n, extra = 64*n+63-d-extra, d+13
    return n


def launch(p, z, j, word):
    return (body(p, z, j, word)+1) << (6*j)


def gain(p, z, end, fresh, v):
    rise = body(p, z, end, v)-(12+26*z)
    if fresh:
        return rise << (6*end)
    return (64*rise-preview(p, end, v)) << (6*(end-1))


def split(span):
    s = span//64
    if s < 1:
        raise ValueError("no launch")
    k = (s & -s).bit_length()-1
    if k % 6:
        raise ValueError("invalid block alignment")
    return k//6, (s >> k)-1


def end_data(n):
    size = 0
    while n and (n+1) % 13:
        size += 1
        n //= 64
    if n < 12 or (n-12) % 26:
        raise ValueError("invalid terminal")
    return size, (n-12)//26


def readout(span, fixed=None):
    """Read the whole tape from the same row as the gated positive or negative sample."""
    j, n = split(span)
    length, z = end_data(n)
    p = fixed if fixed is not None else decode_program(z)
    data = []
    for i in range(length):
        residue = (n+1)*pow(64, j+i, 13) % 13
        data.append("1" if residue in (1, 3) else "0")
        n //= 64
    return p, j % p.size, "".join(data)


@dataclass(frozen=True)
class Display:
    empty: bool
    zero: bool
    one: bool
    marked_phase: bool
    marked_one: bool
    inputs: str
    pulse: bool


def display(values, pulse):
    bits = [values[i-2] == "1" for i in (2, 4, 15, 29, 24)]
    return Display(*bits, values[7:10], pulse == "1")


@lru_cache(maxsize=128)
def screen(residue, backend="auto"):
    """Independent light cones after reducing the upper strip by its period of 26 ticks."""
    t = 32*residue+1
    device, (a, b) = sample(BASE, [(t, t+2, 28), (t+1, t+10, 1)], backend)
    return device, display(a, b)


def check_display(p, phase, word, observed):
    active = bool(word) and p.armed(phase)
    one = word[:1] == "1"
    inputs = "1"+str(int(not one))+str(int(not active))
    want = Display(not word, word[:1] == "0", one, active, one and active, inputs, one and active)
    if observed != want:
        raise AssertionError((phase, word, observed, want))


@dataclass(frozen=True)
class Step:
    start: int
    phase: int
    head: str | None
    inputs: str
    pulse: bool
    pop: int
    end: int


def first(reader, t, j):
    """Test every strobe up to and including the first clearance."""
    depth = ring.distance(6*(j+1))
    target = "0"*(depth-3)+"1"
    for u in range(1, (1 << (6*(j+1)))+1):
        if reader.window(t+P*u, 1-depth, depth-2) == target:
            return u
    raise AssertionError("missing clearance")


def replay(p, word, steps=2, *, packed=False, full=False, backend="auto", strip=128):
    """Check probes against a separate runner on full input or on reduced periods.

    Full mode builds the complete input and compares every measured cell
    through each relative request. Reduced mode checks lower and upper
    probes separately from BASE on their proved periodic representatives.
    """
    if steps < 1:
        raise ValueError("need a positive number of observations")
    z = encode_program(p) if packed else 0
    origin = launch(p, z, 0, word)
    if full:
        initial = seed(origin, backend)
        observer = ring.Observer(initial, None, strip)
        distance = width(initial, -initial.start)
        if distance != 64*origin:
            raise AssertionError("wrong starting width")
    else:
        distance = 64*origin
    t, result, device = 0, [], None
    expected = list(p.program.states(word, steps))
    for i in range(steps):
        span = distance+2*t
        j, n = split(span)
        size, payload = end_data(n)
        target = decode_program(payload) if packed else p
        current = span//64
        if full:
            a = display(observer.window(t, 2, 28), observer.window(t+1, 9))
        else:
            device, a = screen(current % 13, backend)

        if a.empty:
            u, fresh, extension = 0, True, 0
        else:
            if full:
                u = first(observer, t, j)
                fresh = observer.window(t+P*u, 2) == "1"
            else:
                reader = ring.Observer(BASE, None, strip)
                period = 1 << (6*(j+1))
                u = first(reader, P*(current % period)+1, j)
                device = ring.verify(BASE, reader.samples, strip, backend)
                _, at_pop = screen((current+u) % 13, backend)
                fresh = at_pop.empty
            v = target.program.rules[j % target.size] if a.one else ""
            extension = gain(target, payload, j+size, fresh, v)
        pop = t+P*u
        end = pop+P*extension
        result.append(Step(t, j % target.size, None if a.empty else str(int(a.one)),
                           a.inputs, a.pulse, pop, end))

        # Compare after observation. The source never selects the probes.
        phase, data = expected[i]
        check_display(p, phase, data, a)
        if readout(span+2, None if packed else p) != (p, phase, data):
            raise AssertionError("same-row program or tape mismatch")
        if j != i or current != launch(p, z, i, data):
            raise AssertionError("wrong starting state")
        if not data:
            break
        if current+u != launch(p, z, i+1, data[1:]) or fresh != (len(data) == 1):
            raise AssertionError("wrong pop")
        if (distance+2*end)//64 != launch(p, z, i+1, expected[i+1][1]):
            raise AssertionError("wrong extension")
        t = end
    if full:
        device = ring.verify(initial, observer.samples, strip, backend)
    return device, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--word", default="1")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--steps", type=int, default=2)
    parser.add_argument("--full", action="store_true", help="build full patch and replay actual probe times")
    parser.add_argument("--packed", action="store_true", help="include table in terminal")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    source = Target(Program(tuple(args.rules.split(","))), args.mark)
    number = encode_program(source) if args.packed else 0
    print("terminal payload", number, "initial strobe", launch(source, number, 0, args.word))
    used, events = replay(source, args.word, args.steps, packed=args.packed, full=args.full,
                          backend=args.backend)
    print(used, "full patch" if args.full else "period reduction",
          "packed" if args.packed else "fixed table")
    for record in events:
        print(record)
