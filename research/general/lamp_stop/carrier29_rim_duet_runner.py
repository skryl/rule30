"""An autonomous stream of overwritten markers and charged decisions.

With no table the finite list of literal bits ends in a periodic all-true
continuation. With a table the physical sum of all successive high writes
determines which preloaded two-bit command reaches a stationary receiver.
No changes are made after loading either board.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rim_duet_fan as fan
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Result(NamedTuple):
    engine: str
    states: str
    tick: int
    index: int
    reply: int
    following: int


@cache
def record(b, large=False):
    """Each return has phase 9, the same as entry."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    g = route.GATE
    if large:
        code = g[b]+pair.USE*173+g[1]+pair.USE*23+g[1]*31
    else:
        code = g[b]+g[1]*2+pair.USE*2
    word = pair.field(code, 9)
    assert code.count("0") % 29 == 0
    assert len(word) == (119455 if large else 3251)
    return word


def row(a, literals):
    """Input-independent periodic continuation, with no record limit."""
    prefix = route.selector(a, 0)[-2075:]
    lane = "".join(record(int(b)) for b in reversed(binary(literals)))
    east = pair.counter.board("")
    return Row(lane+prefix+east.data, -2076-len(lane), record(1)[::-1], east.right)


def board(bits, a, literals, b, commands):
    """A table large enough for every count and every literal stream."""
    m, n = len(binary(bits)), len(binary(literals))
    commands = tuple(commands)
    if len(commands) < 2*m+n+2:
        raise ValueError("supply a command for every possible count and header")
    cells = "1100"*(20*n)+fan.memory("0"*(2*m), commands)
    table = "".join(fan.cell(int(c)) for c in reversed(cells))
    lane = "".join(record(int(c), True) for c in reversed(literals))
    gate = route.selector(a, b)
    west = table+gate[:-2075]+lane+gate[-2075:]
    east = pair.counter.board("1"*(68*m)+bits*300+"0"*(38*m))
    return Row(west+east.data, route.SHIFT+len(lane)-1-len(west), fan.cell(1)[::-1], east.right)


def _states(x, times, width, offset, backend):
    """Read actual full marker words at every candidate scheduled from sizes."""
    windows = set()
    scans = []
    for j, dates in enumerate(times):
        choices = []
        for tick in dates:
            keys = [(t, t-2076-width*j+offset, 2) for t in range(tick, tick+17)]
            windows.update(keys)
            choices.append(keys)
        scans.append(choices)
    windows = sorted(windows)
    engine, samples = sample(x, windows, backend)
    raw = dict(zip(windows, samples))
    states = ""
    for choices in scans:
        for keys in choices:
            if raw[keys[0]] == "00":
                continue
            code = "".join("2" if raw[key][0] == "1" else raw[key][1] for key in keys)
            bit = int(code[0] == "1")
            if not code.startswith(pair.MARK[bit]):
                raise AssertionError((keys[0], code))
            states += str(bit)
            break
        else:
            raise AssertionError("missing physical marker")
    return engine, states


def _verify(states, a, literals):
    expected = str(a)
    for b in literals:
        expected += str((1-int(expected[-1])) & int(b))
    if states != expected:
        raise AssertionError((states, expected))


def walk(a, literals, extra=6, backend="auto"):
    if extra < 0:
        raise ValueError("negative continuation length")
    x = row(a, literals)
    n = len(literals)+extra
    times = [[1470+2407*j+58*k for k in range(j+1)] for j in range(n+1)]
    engine, states = _states(x, times, 3251, 0, backend)
    _verify(states, a, literals+"1"*extra)
    return engine, states


def observe(bits, a, literals, b, commands, backend="auto"):
    commands = tuple(commands)
    x = board(bits, a, literals, b, commands)
    m, n = len(bits), len(literals)
    base = 46*m+20*n
    times = [[1470+87000*j+4350*(46*m+k) for k in range(2*m+j+1)] for j in range(n+1)]
    engine, states = _states(x, times, 119455, route.SHIFT+119455*n, backend)
    _verify(states, a, literals)
    limit = route.BOOT+fan.TICK+4*fan.WIDTH*(base+2*m+n+1)
    _, (t, reply) = fan._first(x, limit, backend)
    if t is None:
        raise AssertionError("no response")
    probes = [(t, fan.PIN, 1), (t+445, -606, 1), (t+2639, fan.SECOND, 1)]
    _, raw = sample(x, probes, backend)
    index = 2*bits.count("1")+states[1:].count("1")+((1-int(states[-1])) & b)
    p, q = map(int, commands[index])
    expected = route.BOOT+fan.TICK+4*fan.WIDTH*(base+index)
    if t != expected or reply != p or list(map(int, raw)) != [p, 1-p, (1-p) & q]:
        raise AssertionError((states, t, reply, raw, index, expected))
    return Result(engine, states, t, index, reply, int(raw[-1]))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, choices=(0, 1))
    p.add_argument("literals")
    p.add_argument("commands", nargs="*")
    p.add_argument("--bits", default="")
    p.add_argument("--b", default=0, type=int, choices=(0, 1))
    p.add_argument("--extra", default=6, type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    if args.commands:
        print(observe(args.bits, args.a, args.literals, args.b, args.commands, args.backend))
    else:
        print(walk(args.a, args.literals, args.extra, args.backend))


if __name__ == "__main__":
    main()
