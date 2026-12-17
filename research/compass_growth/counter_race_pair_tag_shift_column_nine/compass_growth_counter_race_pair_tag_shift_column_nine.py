"""Two site-8 receivers attaining verified delay and window bounds.

Both retain the latest nine physical samples. The fast branch
reports commands three ticks after the head read. The compact
branch waits six ticks and needs only four bits for the alarm.
"""

import argparse
from collections import deque
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, raw, tape
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import EMPTY, IDLE, Token
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=32)
def install(word):
    """Exactly 92 updates of the unprepared field."""
    z = raw(word)
    start = z.start-156
    _, (data,) = sample(z, [(92, start, len(z.data)+156+92)], "python")
    return Row(data, start, z.left)


def direct(bits, slow=False):
    """One sliding test on the register only, oldest bit first."""
    if len(bits) > 9 or set(bits) - {"0", "1"}:
        raise ValueError("expected at most nine bits")
    if bits.endswith("1111" if slow else "10100101"):
        return EMPTY
    if len(bits) < 9:
        return IDLE
    v = int(bits[::-1], 2)
    if slow:
        first = v in (52, 49, 73, 71)
        second = v in (24, 26) or v & 255 in (35, 36)
    else:
        first = v in (416, 394, 74, 58)
        second = v in (208, 197, 293, 285)
    if first or second:
        return Token(1 if first else 2, "0" if bits[2 if slow else 5] == "1" else "1")
    return IDLE


def observe(stream, slow=False):
    bits = ""
    for bit in stream:
        bits = (bits+bit)[-9:]
        item = direct(bits, slow)
        yield item
        if item == EMPTY:
            return


class Trial(NamedTuple):
    stream: str
    edits: tuple
    fast: tuple
    compact: tuple
    items: tuple
    first: tuple


def verify(word, tokens, delay, edits, remove):
    queue = deque((v, (-1, j)) for j, v in enumerate(word))
    items = []
    switched = False
    for t, item in enumerate(tokens):
        read = t-delay
        expected = 5+11*(len(items)//2)+len(items) % 2
        if read != expected:
            if item != IDLE:
                raise AssertionError(("off-clock report", t, item))
            continue
        if edits and read >= edits[0][0] and not switched:
            switched = True
            if remove:
                if queue.popleft()[0] != "0":
                    raise AssertionError(("missing pending zero", read))
            else:
                queue.appendleft(("1" if len(edits) == 2 else "0", (-2, 0)))
        if not queue:
            if item != EMPTY:
                raise AssertionError(("missed alarm", t, item))
            return tuple(items), t
        v, origin = queue.popleft()
        if item != Token(1+len(items) % 2, v):
            raise AssertionError(("head", t, item, v))
        app = PROGRAM.rules[len(items) % 4] if v == "1" else ""
        queue.extend((b, (read, j)) for j, b in enumerate(app))
        items.append((read, v, origin))
    return tuple(items), None


def replay(n, marker=None, *, insert=None, remove=False, admit=None, laps=20, backend="auto"):
    word = tape(n, marker)
    b = block(n)
    if laps < 0:
        raise ValueError("expected nonnegative observation length")
    if sum((insert is not None, remove, admit is not None)) > 1:
        raise ValueError("use one diagnostic at a time")
    edits = ()
    if insert is not None:
        if marker is not None or not 0 <= insert < 2*b:
            raise ValueError("insert after a phase-0 write of an unmarked run")
        edits = ((22*insert+7, 11),)
    elif remove:
        if marker is None:
            raise ValueError("removal requires an extra zero")
        edits = ((22*block(marker)+7, 11),)
    elif admit is not None:
        if marker is not None or not 0 <= admit < 4*b:
            raise ValueError("admit at a second command of an unmarked run")
        edits = ((11*admit+6, 8), (11*admit+6, 10))
    end = 44*b+11+11*laps
    _, data = sample(install(word), ((t, 8, 1) for t in range(end+1)), backend, flips=edits)
    for when, site in edits:
        if site == 8:
            # The cone engine changes the bit after sampling the specified tick.
            data[when] = str(1-int(data[when]))
    stream = "".join(data)
    fast = tuple(observe(stream))
    compact = tuple(observe(stream, True))
    a, one = verify(word, fast, 3, edits, remove)
    c, two = verify(word, compact, 6, edits, remove)
    if a[:len(c)] != c:
        raise AssertionError("command disagreement")
    expected = ((44*b+8, 44*b+11) if remove or (marker is None and not edits)
                else (None, None))
    if (one, two) != expected:
        raise AssertionError(("alarms", one, two, expected))
    return Trial(stream, edits, fast, compact, c, (one, two))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("--marker", type=int)
    cli.add_argument("--insert", type=int)
    cli.add_argument("--remove", action="store_true")
    cli.add_argument("--admit", type=int)
    cli.add_argument("--laps", type=int, default=20)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    run = replay(**vars(args))
    print("raw site-8 samples", len(run.stream), "edits", run.edits)
    print("alarms", run.first, "reads", len(run.items))
    if run.first[0] is not None:
        print("last four reads with origins", run.items[-4:])
        print("fast", run.stream[run.first[0]-8:run.first[0]+1])
        print("compact", run.stream[run.first[1]-8:run.first[1]+1])
    else:
        print("tail", run.stream[-55:])
