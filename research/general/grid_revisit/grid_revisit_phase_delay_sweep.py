"""Read every earlier request pin as the first successful lookup passes it."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_delay_read as read
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Write:
    slot: int
    tick: int
    site: int
    initial: int
    at_write: str
    next_tick: str


def position(k, i):
    if not 0 <= i < k:
        raise ValueError("choose a pin strictly before the selected slot")
    tick = 24820*(k-i)
    return tick, read.pin(i)+tick


def replay(f, g, data="1", ops="H", *, flip=None, backend="auto"):
    x = read.prepare(read.install(f, g, data, ops))
    # The initial row is already complete. Only the observation windows
    # depend on the expected match. In the ordinary run there is no edit.
    k = next((i for i, (a, b) in enumerate(zip(f, g)) if a == b == "1"), None)
    if k is None or k == 0:
        raise ValueError("a sweep requires a first match after slot zero")
    change = None if flip is None else position(k, flip)
    slots = range(k-1, -1, -1)
    windows = [(0, read.pin(i), 1) for i in slots]
    for i in slots:
        t, p = position(k, i)
        windows.extend([(t, p-2, 5), (t+1, p-1, 3)])
    engine, values = sample(x, windows, backend, flip=change)
    writes = []
    for n, i in enumerate(slots):
        before, after = values[k+2*n:k+2*n+2]
        writes.append(Write(i, *position(k, i), int(values[n]), before, after))
    return engine, tuple(writes)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="request bits, slot zero first")
    parser.add_argument("g", help="enables in the same order")
    parser.add_argument("--flip", type=int, help="diagnostic edit after sampling this pin")
    args = parser.parse_args()
    engine, writes = replay(args.f, args.g, flip=args.flip)
    print(engine)
    for item in writes:
        print(item)
