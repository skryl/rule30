"""Fixed-budget local probes of trigger, register and generated operand.

The four controls under test are ordinary cell values. Only the sensitivity
checks edit any cells. A high memory probe at j+3 requires keeping this
extra cell at setup. The same ray may instead be an independent raw bit if
the memory supplied at setup ends at j+2.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_stationary as fixed
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Choice:
    keep: int
    prior: int
    next_bit: int
    old_flip: int
    delay: int
    selected: int
    input_flip: int


@dataclass(frozen=True)
class Trial:
    engine: str
    site: int
    tick: int
    trigger: tuple[int, int]
    operand: tuple[int, int]
    memory: int | None
    ordinary: Choice
    suppressed: Choice


def trial(weights, value, bits="1001", *, last=None, site=0, literal=False, backend="auto"):
    """Compare the two controls at one fixed time and one selected write."""
    if site < 0:
        raise ValueError("station east of or at the origin required")
    if last is None:
        last = 96*sum(weights)+2
    trace = fixed.replay(weights, value, bits, last=last, backend=backend)
    row, _, _ = fixed.install(weights, value, bits, last)
    u = trace.arrival
    j = trace.offset
    if literal:
        if last != j+2 or not bits:
            raise ValueError("literal mode requires a pin just after the retained triple")
        contact, operand = 0, -u-3
    else:
        if last < j+3:
            raise ValueError("insufficient memory")
        contact = trace.release-j//2-2
        operand = contact-u-3
    tick = u+site+1
    source = trace.release, trace.source
    arg = contact, operand
    probe = ((contact, operand, 1), (tick, site-1, 3), (tick+1, site, 1), (tick+2, site, 1))

    def read(edits):
        eng, (memory, cells, early, late) = sample(row, probe, backend, flips=edits)
        return eng, int(memory), tuple(map(int, cells)), int(early), int(late)

    def branch(edits):
        eng, memory, (west, prior, selector), early, late = read(edits)
        _, _, _, edited, _ = read(edits+[(tick, site)])
        _, _, second, immediate, delayed = read(edits+[arg])
        keep = 1-selector
        if early != west ^ (prior | selector) or early ^ edited != keep:
            raise AssertionError("fixed-time register test failed")
        if second != (west, prior, selector) or immediate != early or delayed == late:
            raise AssertionError("operand ray failed to arrive on schedule")
        record = Choice(keep, prior, early, edited, selector+1,
                        (early, late)[selector], (immediate, delayed)[selector])
        return eng, memory, record

    engine, a, x = branch([])
    _, b, y = branch([source])
    if a != b or x.keep == y.keep:
        raise AssertionError("trigger did not switch the stationary link")
    for z in (x, y):
        if (z.selected != z.input_flip) != (z.delay == 2):
            raise AssertionError("wrong address")
    return Trial(engine, site, tick, source, arg, a, x, y)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("value", type=int)
    p.add_argument("--weights", nargs="+", type=int, default=(1, 2, 4, 8))
    p.add_argument("--last", type=int)
    p.add_argument("--site", type=int, default=0)
    p.add_argument("--bits", default="1001")
    p.add_argument("--literal", action="store_true")
    p.add_argument("--backend", default="auto")
    info = trial(**vars(p.parse_args()))
    print(info.engine, "station", info.site, "tick", info.tick)
    print("trigger", info.trigger, "operand", info.operand, info.memory)
    print("ordinary", info.ordinary)
    print("suppressed", info.suppressed)


if __name__ == "__main__":
    main()
