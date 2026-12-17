"""Load computed Rule 30 gates and use them immediately in later writes."""
import argparse
from dataclasses import dataclass

from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import INITIAL, FINAL, PACKETS, apply, assemble, physical
from research.general.watched.watched import locked, tick, number

RINSE = (2385, 3, 3)
ADDRESSES = (50, 41, 39, 42, 70, 88, 71, 66, 33, 46, 43, 52, 68, 40, 45, 34)
ROUTES = (
    (5, 8, 3, 4, 5, 6, 3, 8, 8, 6, 9, 9, 1, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (4, 1, 2, 2, 6, 9, 5, 1, 8, 7, 9, 5, 9, 8, 8, 4, 8, 8, 9, 7, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (1, 3, 7, 7, 6, 5, 9, 9, 5, 6, 7, 8, 7, 7, 5, 7, 5, 7, 7, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 3, 2, 8, 7, 4, 4, 4, 7, 7, 8, 5, 7, 8, 1, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (5, 8, 7, 9, 8, 9, 1, 4, 5, 7, 5, 9, 7, 9, 7, 9, 7, 8, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (2, 8, 5, 6, 9, 5, 5, 6, 3, 9, 8, 9, 8, 8, 9, 5, 6, 7, 9, 9, 9, 1, 1, 5, 9, 3, 3, 3, 3, 3),
    (2, 8, 5, 6, 9, 5, 5, 6, 3, 9, 8, 9, 8, 8, 7, 6, 8, 8, 6, 3, 2, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (2, 8, 5, 6, 9, 5, 5, 6, 3, 8, 5, 8, 3, 8, 9, 3, 8, 4, 9, 9, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (2, 8, 5, 6, 9, 5, 5, 6, 3, 9, 8, 9, 8, 9, 6, 5, 9, 8, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (9, 9, 9, 9, 7, 8, 9, 8, 6, 5, 9, 8, 5, 8, 9, 9, 9, 4, 7, 5, 7, 1, 7, 3, 3, 3, 3),
    (9, 9, 9, 9, 7, 8, 9, 8, 6, 5, 9, 9, 6, 7, 7, 8, 5, 5, 8, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (5, 8, 7, 9, 8, 9, 1, 4, 5, 7, 5, 9, 7, 9, 7, 9, 6, 8, 7, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (1, 3, 4, 3, 8, 8, 5, 6, 5, 7, 5, 7, 7, 6, 9, 4, 3, 5, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (1, 3, 7, 7, 6, 5, 9, 9, 5, 6, 7, 8, 7, 7, 7, 5, 9, 7, 7, 8, 9, 8, 8, 1, 9, 3, 3, 3, 3),
    (3, 7, 4, 7, 3, 3, 5, 3, 9, 8, 9, 5, 5, 7, 7, 9, 5, 7, 7, 7, 3, 3, 9, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (5, 8, 3, 4, 5, 6, 3, 8, 8, 6, 9, 9, 1, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
)


def block(g, a, b):
    """2900 ticks. Each of the 16 selectors uses exactly 206 ticks."""
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a four-bit opcode and two one-bit inputs")
    return RINSE + assemble(f"{int(a)}{int(b)}-", ROUTES[g])


def stream(tasks, tail=FINAL):
    """A task is a (gate, a, b) triple or one of the characters 01?-."""
    commands = []
    for task in tasks:
        if isinstance(task, tuple):
            commands.extend(block(*task))
        elif task in PACKETS:
            commands.extend(PACKETS[task])
        else:
            raise ValueError("expected a (gate, a, b) triple or a character in 01?-")
    return tuple(commands) + tuple(tail)


@dataclass(frozen=True)
class Result:
    first: int | None
    stable: int | None
    visits: tuple


def _events(tasks, word):
    q = word & 1
    time = 0
    visits = {}
    for task in tasks:
        if isinstance(task, tuple):
            g, a, b = task
            visits[time + 2394] = ("NAND", 1, a, None)
            visits[time + 2494] = ("NAND", 1 - a, b, None)
            visits[time + 2594] = ("clear", 1 - ((1 - a) & b), None, None)
            visits[time + 2694] = ("archive", 0, None, a + 2*b)
            q = g >> (a + 2*b) & 1
            time += 2900
            visits[time] = ("load", q, None, None)
        else:
            bit = int(task) if task in "01" else None
            visits[time] = (f"op {task}", q, bit, None)
            q = apply(task, q)
            if q is None:
                return visits, time + 1
            time += 100
    visits[time] = ("probe", q, None, None)
    return visits, time + 1 if q else None


def replay(tasks, word=INITIAL):
    """Check the full physical cone against the command and register traces."""
    tasks = tuple(tasks)
    if word < 0 or (not locked(word) and (not tasks or not isinstance(tasks[0], tuple))):
        raise ValueError("expected a nonnegative word, locked unless starting with a gate")
    commands = stream(tasks)
    pulses = plan(commands)
    events, first = _events(tasks, word)
    visits = []
    x = word << 1
    horizon = first if first is not None else len(pulses)
    for t, row in enumerate(physical(commands, word, horizon)):
        c = pulses[t] if t < len(pulses) else 0
        assert row >> 5 == (x << 1) | c
        if t in events:
            name, q, bit, index = events[t]
            w = row >> 7
            assert not (x & 1) and locked(w) and (w & 1) == q
            if bit is not None:
                assert (row & 1) == bit
            if index is not None:
                assert (x & 0xffffffff) == 0xaaaaaaa4
                for k, address in enumerate(ADDRESSES):
                    assert (w >> (address - 2) & 1) == (k >> index & 1)
            visits.append((t, name, w))
        if (row >> 5) & 3 == 2:
            assert t == first
            return Result(t, None, tuple(visits))
        if t == len(pulses):
            assert first is None and (x & 8191) in STABLE
            return Result(None, t, tuple(visits))
        x = tick(c, x)
    raise AssertionError("missing expected report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tasks", nargs="*", default=["6,1,0", "1?"])
    parser.add_argument("--word", type=number, default=INITIAL)
    args = parser.parse_args()
    tasks = []
    for token in args.tasks:
        if "," in token:
            tasks.append(tuple(map(number, token.split(","))))
        else:
            tasks.extend(token)
    r = replay(tasks, args.word)
    print("tick | operation | site 2 | right word length")
    for time, name, w in r.visits:
        print(f"{time:4d} | {name:9s} | {w & 1:6d} | {w.bit_length():17d}")
    if r.first is not None:
        print("First 01 at tick", r.first)
    else:
        print("Permanent silence proved at tick", r.stable)


if __name__ == "__main__":
    main()
