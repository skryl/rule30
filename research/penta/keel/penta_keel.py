"""A causal reader using one north-east ray after installation.

Only elapsed time and one raw bit reach the step function. The time
arithmetic holds the masked queue externally. The sampler detects exact
returns of whole suffixes without using the panel's list of distances.
"""
import argparse
from dataclasses import dataclass, replace

from research.compass.tally.compass_tally import calibration, evolve
from research.penta.sail.penta_sail import Orbit, Visit
from research.penta.veil.penta_veil import MATCH, Q
from research.general.rule30.rule30 import Program, Row, binary


def encode(v):
    n = 0
    for b in reversed(v):
        n = 2*n + 1 + int(b)
    return n


def decode(n):
    return bin(n + 1)[3:][::-1]


def layout(word):
    """Continuation and masked data pairs, then a final mark and mask."""
    salt = int(word[-1]) if word else 0
    return "".join("1" + str(int(b) ^ salt) for b in binary(word)) + "0" + str(salt)


def fit(word):
    s = 0
    for r, b in enumerate(layout(word)):
        if calibration(Q.header, Q.distance(r), 32*s+1) != int(b):
            s += 1 << r
    return s


def compile_row(word):
    west = 2 * (32 * 2**(2*len(word)+2) + 1)
    y = evolve(5 << west, 32*fit(word)+1)
    return Row(f"{y:0{west+3}b}"[::-1], -west)


@dataclass(frozen=True)
class Ticket:
    j: int = 0
    r: int = 0
    tape: str = ""
    mode: int = 0    # 0 searching, 1/2 comparing, 3 serving
    k: int = 0       # final search flag or head index
    n: int = 0       # pending appendant length

    def done(self):
        return self.mode == 3 and not self.n and not self.tape

    def slot(self, i):
        return max(0, i+1 - self.r//2) % (2 << self.r)

    def phase(self):
        if self.mode < 3:
            return (1 << self.r) if self.mode else 0
        if self.n:
            return self.slot(self.k + len(self.tape))
        return self.slot(self.k) + ((1 << self.r) if self.tape[:1] == "1" else 0)

    def fields(self):
        return self.phase(), self.j, self.r, encode(self.tape), self.mode, self.k, self.n


def width(u):
    return max(0, u.bit_length()-1) // 7


def stamp(u, c):
    fields = c.fields()
    size = max(width(u)+1, max(fields).bit_length(), c.r+1)
    v = 2 + int(c.done())
    for x in reversed(fields):
        v = (v << size) + x
    return v


def ticket(u):
    if not u:
        return Ticket()
    d = width(u)
    mask = (1 << d) - 1
    j, r, v, mode, k, n = [(u >> (i*d)) & mask for i in range(1, 7)]
    return Ticket(j, r, decode(v), mode, k, n)


def alarm(u):
    return 3 << (7*width(u)) <= u


def action(program, c, b):
    if c.mode == 0:
        return replace(c, mode=1+b)
    if c.mode < 3:
        a = c.mode-1
        if a == b:
            return replace(c, j=c.j+1, mode=0)
        if c.k:
            return Ticket(c.j, c.r, c.tape, 3)
        if not c.r % 2:
            return Ticket(c.j, c.r+1, c.tape, 0, 1-a)
        return Ticket(c.j, c.r+1, c.tape+str(a))
    if c.n:
        app = program.rules[(c.k-1) % len(program.rules)]
        return replace(c, tape=c.tape+str(int(app[-c.n]) ^ b), n=c.n-1)
    app = program.rules[c.k % len(program.rules)] if b else ""
    return replace(c, tape=c.tape[1:], k=c.k+1, n=len(app))


def step(program, u, b):
    return u if alarm(u) else stamp(u, action(program, ticket(u), b))


def scan(program, sample):
    u = 0
    while not alarm(u):
        z = sample(u, -2-ticket(u).j)
        later = step(program, u, z.bit)
        if later <= u:
            raise AssertionError("nonincreasing date")
        yield Visit(u, z, later)
        u = later


def replay(word, program=MATCH, commands=4):
    """Validate the observer against a separate tag interpreter."""
    sample = Orbit(compile_row(word))
    stream = scan(program, sample)
    trace = []
    for r, d in enumerate(layout(word)):
        while True:
            a, b = next(stream), next(stream)
            trace.extend((a, b))
            if a.sample.bit != b.sample.bit:
                if a.sample.bit != int(d) or a.sample.ray != -Q.distance(r):
                    raise AssertionError(("calibration", r, d, a))
                break
    ray = trace[-1].sample.ray
    service = len(trace)
    if service != 2 * (-ray + 2*len(word)):
        raise AssertionError("incorrect scan length")
    masks = {}
    for k, (phase, queue) in enumerate(program.states(word, commands)):
        if len(trace) != service + 2*k + len(queue) - len(word):
            raise AssertionError(("visit", k, queue))
        if alarm(trace[-1].later) != (not queue):
            raise AssertionError(("exhaustion", k, queue))
        if not queue or k == commands:
            break
        head = next(stream)
        trace.append(head)
        if head.sample.bit != int(queue[0]):
            raise AssertionError(("head", k, queue, head))
        if k >= len(word):
            key = masks[k]
            if not key.u < head.u or key.sample.ray != head.sample.ray:
                raise AssertionError(("return", k))
            if int(ticket(head.u).tape[0]) != key.sample.bit ^ head.sample.bit:
                raise AssertionError(("mask", k))
        app = program.rules[phase] if queue[0] == "1" else ""
        for a in range(len(app)):
            write = next(stream)
            masks[k+len(queue)+a] = write
            trace.append(write)
    for a, b in zip(trace, trace[1:]):
        if not 0 < b.sample.site - a.sample.site <= b.sample.tick - a.sample.tick:
            raise AssertionError(("speed", a, b))
    if any(v.sample.ray != ray for v in trace[service:]):
        raise AssertionError("service ray changed")
    return trace


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="00,01")
    ap.add_argument("--words", default="10,01")
    ap.add_argument("--commands", type=int, default=4)
    ap.add_argument("--dates", action="store_true", help="show full strobe dates")
    args = ap.parse_args()
    if args.commands < 0:
        ap.error("use nonnegative command count")
    for w in args.words.split(","):
        trace = replay(w, Program(tuple(args.rules.split(","))), args.commands)
        print("input", w or "empty", "setup", layout(w), "phase", fit(w))
        for i, v in enumerate(trace):
            c = ticket(v.u)
            if c.mode == 3:
                print(f" {i} {'key' if c.n else 'pop'} k={c.k} ray={v.sample.ray}"
                      f" phase={v.u % (2 << c.r)} tape={c.tape or '-'} bit={v.sample.bit}")
                if args.dates:
                    print("  u", v.u)
        print("alarm", alarm(trace[-1].later))


if __name__ == "__main__":
    main()
