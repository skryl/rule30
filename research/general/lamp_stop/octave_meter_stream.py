"""Repeated physical sign comparisons inside the Meter signed register."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import octave_meter as meter
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.overview.hidden_tile import _BACK


def length(g):
    return 46*g+1


def gate(g):
    """A low rail with an inverting last cell, a neutral field and a high rail."""
    return "0"+".N.N"*(length(g)-1)+".N.H"+"."*(10*g)+".N.N"*length(g)


def command(c, g):
    if c == "?":
        return gate(g)
    op, active = next(meter.terms(c))
    return op+(".N.N" if active else ".H.H")*90


def layout(B, script):
    g = B+len(script)+1
    return "".join(command(c, g) for c in script)+"0"+"."*(10*(g-1))+".0.1"


def ticks(g):
    return 3742+18520*length(g)+8880*g


def distance(g):
    return 1241+6188*length(g)+3060*g


def port(B, script):
    g = B+len(script)+1
    return meter.origin(len(script))+(distance(g)-279701)*script.count("?")


def aim(B, script):
    g = B+len(script)+1
    return meter.date(B, len(script))+(ticks(g)-837142)*script.count("?")


@lru_cache(maxsize=2)
def cap(cutoff, p):
    if not meter.PIN.is_file():
        raise ValueError("build hidden_tile_pin first")
    clock = "".join(str(meter.phase.pair(p+r)) for r in range(34))
    return meter._inverse("1", cutoff, (clock*(cutoff//34+1))[:cutoff])


@lru_cache(maxsize=16)
def edge(cutoff, p):
    """Rightmost 16 cap cells. No earlier cell is in the replay cone."""
    # At the cutoff the restored checkerboard starts with 1 at the edge.
    # The inverse in the moving frame uses only two neighbors on the right.
    lo = hi = 0x55
    remaining = cutoff
    seen = {}
    while remaining:
        state = remaining % 34, lo, hi
        if state in seen:
            remaining %= seen[state]-remaining
            if not remaining:
                break
        seen[state] = remaining
        remaining -= 1
        lo, pair = _BACK[meter.phase.pair(p+remaining)][lo]
        hi, _ = _BACK[pair][hi]
    return f"{hi:08b}{lo:08b}"


def install(q, w, script, *, cone_only=False):
    """Installation does not evaluate any predicates on the running count."""
    source = meter.select.source(q, w)
    B = meter.capacity(len(q))
    data = []
    p = 24
    for op in layout(B, script):
        data.append(meter.read(p))
        p = (p+13) % 34
        if op != ".":
            data.append(meter.panel(op, p))
            p = (p+19) % 34
    data.append(meter.read(p))
    body = "".join(data)[::-1]
    T = aim(B, script)+414
    if len(body) != port(B, script)+519+T:
        raise AssertionError("misaligned receiver")
    cover = (edge if cone_only else cap)(T, (p+13) % 34)
    return Row(cover+body+source, -519-T-len(cover), "01", meter.select.east())


@dataclass(frozen=True)
class Check:
    count: int
    tick: int
    site: int
    bit: int
    hop: int
    delay: int
    next_tick: int
    next_site: int


@dataclass(frozen=True)
class Plan:
    checks: tuple[Check, ...]
    hit: int | None
    end: int


def schedule(q, w, script, flip=None):
    if len(binary(q)) != len(binary(w)):
        raise ValueError("one payload bit per request")
    if flip is not None and ("1" not in q or not 0 <= flip < script.count("?")):
        raise ValueError("choose an actual comparison numbered from zero")
    B = meter.capacity(len(q))
    T = aim(B, script)+414
    if "1" not in q:
        return Plan((), None, T)
    k = q.index("1")
    z = 2*(len(q)-1-k)+int(w[k])
    g = B+len(script)+1
    bit = 1
    t = 1242+3060*(B-z)
    i = port(B, script)-675+t
    checks = []
    for c in script:
        if c == "?":
            changed = flip == len(checks)
            low = max(z, 0)
            at = t+3742+9294*(length(g)-low)+8880*max(-z, 0)
            site = i-1241-3060*(length(g)-z)
            delay = 68*(length(g)-low) if changed else 0
            test = int(z <= 0)
            hop = 871 if test ^ changed else 905
            t += ticks(g)+delay
            i += delay-distance(g)
            checks.append(Check(z, at, site, test, hop, delay, t, i))
            if changed:
                return Plan(tuple(checks), None, T)
            bit = 1
        else:
            op, active = next(meter.terms(c))
            bit = {"H": bit, "N": 1-bit, "0": 0, "1": 1}[op]
            use = (2*bit-1)*active
            z += use
            t += 837142-3060*use
            i -= 279701+3060*use
    return Plan(tuple(checks), T-414-11940*z if z > 0 else None, T)


def replay(q, w, script, *, flip=None, scan=False, backend="auto"):
    if backend == "auto" and not EXE.is_file():
        raise ValueError("build orbit_fast first")
    row = install(q, w, script, cone_only=True)
    plan = schedule(q, w, script, flip)
    pin = None if flip is None else (plan.checks[flip].tick, plan.checks[flip].site)
    probes = []
    expected = []
    for c in plan.checks:
        probes.extend([(c.tick, c.site, 17),
                       (c.tick+c.hop, c.site-1194+c.hop, 17),
                       (c.next_tick, c.next_site, 17)])
        expected.extend([meter.MARKS[c.bit], meter.MARKS[int(c.hop == 905)],
                         meter.MARKS[int(c.delay == 0)]])
    t = plan.hit or plan.end
    probes.extend([(t, -519, 536), (t+9, -519, 2)])
    engine, values = sample(row, probes, backend, flip=pin)
    if values[:-2] != expected:
        raise AssertionError((probes[:-2], expected, values[:-2]))
    if (values[-2] == meter.marker()) != bool(plan.hit) or (not plan.hit and values[-1] != "01"):
        raise AssertionError(("receiver", t, values[-2:]))
    if scan:
        _, seen = first(row, meter.MARKS[0], t if plan.hit else t+8, engine, site=0, flip=pin)
        if seen != plan.hit:
            raise AssertionError(("low suffix", plan.hit, seen))
    return engine, plan


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q")
    parser.add_argument("w")
    parser.add_argument("script", help="Meter commands, with ? at each sign check")
    parser.add_argument("--flip", type=int, help="zero-based comparison at which to flip its raw result")
    parser.add_argument("--scan", action="store_true", help="check detector suffix at each tick")
    args = parser.parse_args()
    print(replay(args.q, args.w, args.script, flip=args.flip, scan=args.scan))
