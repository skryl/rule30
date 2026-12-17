"""A real Queue tap read through three Field gates and one stationary Key."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_focus.compass_queue_flare_focus import APPEND, LEFT, _inverse, layout, raw_origin, tap, upper
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def pad(p, enabled):
    return (146 if enabled else 402) if p else (770 if enabled else 1794)


def _lower(j):
    """Build the three mandatory western packet preimages."""
    a = j-17
    wall = "".join(bit(37+i-a) for i in range(9, a))
    y = int((wall+f"{721:016b}"[::-1])[::-1], 2)
    width = j-1-9
    for _ in range(3):
        for pair in (1, 2)*4:
            width -= 1
            y = _inverse(y >> 1, width, pair)
        y |= 282 << width
        width += 9
    if width != j+2-9:
        raise AssertionError("wrong packet position")
    return y, width


def encode(g, enabled):
    t = g.plan.opening
    j = 159+104*(t+24)
    y, width = _lower(j)
    y |= pad(g.polarity, enabled) << width
    width += 11
    highs = []
    z = g.top
    for _ in range(t):
        highs.append(z & 3)
        z = evolve(z, 1)
    for above in reversed(highs):
        width -= 1
        y = _inverse(y >> 1, width, above)
    size = g.width+104*24+13
    return Row(f"{(y | (g.top << width)):0{size}b}"[::-1], 9, LEFT)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    command: int
    launch: int
    tape: str
    raw_tap: int
    phase_site: int
    polarity: int
    pulse: int
    first: int | None


def replay(program, word, count, mark, *, origin=None, backend="auto", diagnostic=False):
    if not 0 <= mark < len(program.rules) or not 0 <= count <= len(word):
        raise ValueError("phase or initial prefix length out of range")
    q = origin or raw_origin(program)
    g = layout(program, word[:count], word[count:], q)
    t = g.plan.opening
    j = 159+104*(t+24)
    pin = j+13
    enabled = count % len(program.rules) == mark
    row = encode(g, enabled)
    states = list(program.states(word, count))
    if states[-1][1] != word[count:]+g.plan.writes:
        raise AssertionError("unexpected first generation")
    if evolve(g.top, q.period << (3*count+1)) ^ g.top != 1:
        raise AssertionError("missing Queue tap")
    raw = "".join(program.rules)
    table = evolve(g.top, q.period-1) >> (q.edge+1-g.ray)
    if table % (1 << len(raw)) != int(raw[::-1] or "0", 2):
        raise AssertionError("wrong program header")
    head = states[-1][1].startswith("1")
    hit = int(head and enabled)
    phase = j+2+(8 if g.polarity else 10)
    commands = []
    for i, (_, v) in enumerate(states):
        u = q.period*(launch(3*i, v)-g.age)
        commands.append((u, pin-t+u, q.right-g.ray))
    if commands[-1][0] != t:
        raise AssertionError("wrong launch time")
    probes = [(t, j-7, 21), (t+7, j, 3), (t+8, j+1, 7),
              (t+15, j, 1), (t+16, j+1, 1), (t+24, j-17, 18)]
    mode, values = sample(row, commands+probes, backend)
    for i, command in enumerate(commands):
        y = int(values[i][::-1], 2)
        if y != evolve(g.top, command[0]):
            raise AssertionError("lost Queue ray")
        v = y >> (tap(q, 3*i+1)-g.ray)
        ref = upper(q, 3*i+1, 1 << (3*i))
        if ((v ^ ref) & 1) != int(states[i][1].startswith("1")):
            raise AssertionError("wrong head at genuine launch")
    actual = [int(v[::-1], 2) for v in values[len(commands):]]
    inlet = 282+(pad(g.polarity, enabled) << 9)+(int(head == g.polarity) << 20)
    expected = [inlet, 5, 30+64*(1-hit), hit, 1-hit, 721+((1-hit) << 17)]
    if actual != expected:
        raise AssertionError(("incorrect gate trace", actual, expected))
    date = 315+209*(t+24)

    def alarm(changes, want):
        _, u = first(row, "0011", date+11, backend, site=-2, flips=changes)
        if u != (date if want else None):
            raise AssertionError(("incorrect stationary report", changes, u, want))
        return u

    report = alarm([], hit)
    if diagnostic:
        alarm([(t, pin)], enabled and not head)
        alarm([(t, phase)], head and not enabled)
        alarm([(t+7, j+1)], not hit)
        alarm([(t+15, j)], False)
        alarm([(t+16, j+2)], False)
        alarm([(t+16, j+3)], not hit)
        alarm([(t+15, j), (t+16, j+2)], hit)
        alarm([(t+15, j), (t+16, j+3)], False)
        for prior in ([], [(t+7, j+1)]):
            bits = []
            for changes in (prior, prior+[(t+8, j+7)]):
                _, (v,) = sample(row, [(t+16, j+1, 1)], backend, flips=changes)
                bits.append(v)
            if (bits[0] == bits[1]) != bool(prior):
                raise AssertionError("incorrect pulse control")
    return Result(mode, len(row.data), count, t, states[-1][1], pin, phase,
                  g.polarity, hit, report)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    print(replay(APPEND, **vars(parser.parse_args())))
