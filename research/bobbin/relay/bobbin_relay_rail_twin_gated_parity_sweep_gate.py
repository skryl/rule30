"""Read a post-debit sequence of programmed physical OR/NOR updates."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_bank as bank
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep as sweep
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep_join as join
from research.general.rule30.rule30 import Row


# Each menu covers both possible payments. The second menu complements
# every requested output of the first, holding the actual launch fixed
# outside the short program block. None is an explicit stop symbol.
MENUS = (
    (((0, 0, 0), (0, 1, 1)), ((1, 0, 0), None)),
    (((0, 0, 1), (1, 1, 0)), ((1, 0, 1), (0, 1, 0))),
)
# Public alignment, marker rank, then stage multiplicities by example.
# Each tuple (K,M,i,j) satisfies 155K+189M+696 = base + 2i + j.
DEMO = {
    1: (3584, 7, ((4, 12, 0, 0), (15, 3, 1, 2), (15, 3, 2, 0), (4, 14, 2, 374))),
    2: (8192, 12, ((13, 29, 0, 0), (24, 20, 1, 2), (24, 20, 2, 0), (35, 11, 2, 4))),
}


def symbol(job):
    if job is None:
        return (0, 0, 1, 0, 0)
    a, b, inv = job
    return a, b, 0, 0, inv


def value(job):
    if job is None:
        return 0
    a, b, inv = job
    return inv ^ (a | b)


def logic(word):
    def step(bits):
        return tuple(z ^ (a | b) for a, b, z in zip(bits, bits[1:], bits[2:]))
    y = step(word)
    return y[0], step(y)[0]


@lru_cache(maxsize=8)
def panel(slots, menu):
    """Greedy triangular erase/set. Inputs are only public layout and literal jobs."""
    base, rank, _ = DEMO[slots]
    mark = bank.taps(rank+1)[-1]
    assert mark + slots*10 < 216
    content = bank.PLATE ^ (1 << mark)
    for s in range(slots):
        for p in range(2):
            trace = bank.PULSE[2:]+bank.PULSE*(1+base+p)+"0"*(50+(mark-123)//5+2*s)
            for off, desired in enumerate(symbol(menu[p][s])):
                q = mark+1+10*s+5*p+off
                actual = bank.drive(content, trace, (2 << q)-1) >> q & 1
                content ^= (desired ^ actual) << q
    return content


def launch(slots, menu, sample, guard, *, backend="auto"):
    base, _, configs = DEMO[slots]
    k, m, i, j = configs[sample]
    if 155*k+189*m+696 != base+2*i+j:
        raise ValueError("wrong compact count")
    x = bank.launch(k, m, 23*k+10+30*m-j, guard, backend=backend)
    return Row(f"{panel(slots, menu):0216b}"+x.data[216:], x.start, x.left, x.right)


class Run(NamedTuple):
    backend: str
    pulse_end: int
    activation: int
    ray: int
    admitted: bool
    fields: tuple
    interim: tuple
    replies: tuple


def observe(row, slots, budget, *, backend="auto"):
    engine, packet, read = sweep.record(row, budget, backend=backend)
    alarm = sweep.walk(engine, packet, read)
    p = alarm.paid
    tick, x = alarm.tick+1, alarm.position+1
    y, state = -951, 0
    for t in range(tick):
        dx, state = join.pilot(state, read(t, y-4, 5) if state is not None else 0)
        y += dx
    fields, interim, replies = [], [], []
    for s in range(slots):
        when, origin = tick+2*s, x-8*s
        # Read the five operand cells, their first intermediate and the
        # actual output of the next two local rules.
        start = origin-1-5*p
        word = tuple(read(when, start-d) for d in range(5))
        mid = read(when+1, start-1)
        last = read(when+2, start-2)
        if logic(word) != (mid, last):
            raise AssertionError("wrong physical operation")
        fields.append(word)
        interim.append(mid)
        replies.append(last)
    return Run(engine, alarm.alert, tick, alarm.ray, x == y,
               tuple(fields), tuple(interim), tuple(replies))


def verify(slots, sample, guard=0, *, backend="auto"):
    base, rank, configs = DEMO[slots]
    _, _, i, j = configs[sample]
    p = int(j != 0)
    zero = i == p
    runs = []
    for menu in MENUS:
        x = launch(slots, menu, sample, guard, backend=backend)
        hit = observe(x, slots, 160+15*base, backend=backend)
        if hit.admitted != zero:
            raise AssertionError("wrong contact")
        if zero:
            if hit.ray != bank.taps(rank+1)[-1]:
                raise AssertionError("wrong program address")
            if hit.fields != tuple(map(symbol, menu[p][:slots])):
                raise AssertionError("wrong programmed bits")
            if hit.replies != tuple(map(value, menu[p][:slots])):
                raise AssertionError("wrong programmed response")
        runs.append(hit)
    a, b = runs
    if a[:5] != b[:5]:
        raise AssertionError("changed selection")
    if not zero and a != b:
        raise AssertionError("unselected data influenced a sample")
    if zero and any(u == v for u, v in zip(a.replies, b.replies)):
        raise AssertionError("missing output dependence")
    return a, b


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also test two consecutive slots and both guards")
    args = parser.parse_args()
    runs = 0
    for size in ((1, 2) if args.full else (1,)):
        for sample in range(4):
            for guard in range(2 if args.full else 1):
                a, b = verify(size, sample, guard)
                runs += 2
                if not guard:
                    print(size, sample, a, "alternative", b.replies, flush=True)
    print(runs, "ordinary forward orbits")


if __name__ == "__main__":
    main()
