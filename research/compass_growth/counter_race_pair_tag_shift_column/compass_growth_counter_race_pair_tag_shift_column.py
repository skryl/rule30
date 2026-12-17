"""Read an ordinary shift-tag trace using only the site-8 column.

The receiver is a sliding eleven-bit register. Every sample enters
the same filter. A separate four-bit suffix suffices for the alarm.
The independent FIFO check runs after all raw measurements.
"""

import argparse
from collections import deque
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, raw, tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=32)
def install(word):
    """Common 93-tick preparation, preserving the periodic exterior."""
    z = raw(word)
    start = z.start-195
    _, (data,) = sample(z, [(93, start, len(z.data)+195+93)], "python")
    return Row(data, start, z.left)


class Token(NamedTuple):
    gate: int
    head: str | None


IDLE = Token(0, None)
EMPTY = Token(3, None)


def receive(register):
    """At most eleven consecutive samples, oldest first."""
    if len(register) > 11 or set(register) - {"0", "1"}:
        raise ValueError("expected at most eleven bits")
    if register.endswith("1111"):
        return EMPTY
    if len(register) < 11:
        return IDLE
    v = int(register[::-1], 2)
    bit = "1" if register[4] == "0" else "0"
    if v in (197, 293, 285) or v & 1599 == 16:
        return Token(1, bit)
    if v == 98 or v & 1023 in (146, 142) or v & 1823 == 8:
        return Token(2, bit)
    return IDLE


def observe(stream):
    """Emit a token on every tick through the first alarm, if any."""
    register = ""
    for bit in stream:
        register = (register+bit)[-11:]
        token = receive(register)
        yield token
        if token == EMPTY:
            return


class Trial(NamedTuple):
    stream: str
    edits: tuple
    tokens: tuple
    consumed: tuple
    removed: tuple | None
    alarm: int | None


def check(word, tokens, edits, remove):
    """Use physical read ticks for origins. Reports are six ticks later."""
    q = deque((v, (-1, j)) for j, v in enumerate(word))
    changed = False
    consumed = []
    removed = None
    for t, token in enumerate(tokens):
        due = 10+11*(len(consumed)//2)+len(consumed) % 2
        if t != due:
            if token != IDLE:
                raise AssertionError(("false report", t, token))
            continue
        read = t-6
        if edits and not changed and read >= edits[0][0]:
            changed = True
            if remove:
                value, removed = q.popleft()
                if value != "0":
                    raise AssertionError(("expected pending zero", read))
            else:
                q.appendleft(("1" if len(edits) == 2 else "0", (-2, 0)))
        if not q:
            if token != EMPTY:
                raise AssertionError(("missed empty tape", t))
            return tuple(consumed), removed, t
        value, origin = q.popleft()
        if token != Token(1+len(consumed) % 2, value):
            raise AssertionError(("wrong report", t, token, value))
        app = PROGRAM.rules[len(consumed) % 4] if value == "1" else ""
        q.extend((v, (read, i)) for i, v in enumerate(app))
        consumed.append((read, value, origin))
    return tuple(consumed), removed, None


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
        edits = ((22*insert+6, 11),)
    elif remove:
        if marker is None:
            raise ValueError("removal requires an extra zero")
        edits = ((22*block(marker)+6, 11),)
    elif admit is not None:
        if marker is not None or not 0 <= admit < 4*b:
            raise ValueError("admit at a second command of an unmarked run")
        edits = ((11*admit+5, 8), (11*admit+5, 10))
    end = 44*b+10+11*laps
    _, data = sample(install(word), ((t, 8, 1) for t in range(end+1)), backend, flips=edits)
    for tick, position in edits:
        if position == 8:
            # The cone engine applies flips after sampling their own tick.
            data[tick] = str(1-int(data[tick]))
    stream = "".join(data)
    tokens = tuple(observe(stream))
    log = check(word, tokens, edits, remove)
    expected = 44*b+10 if remove or (marker is None and not edits) else None
    if log[-1] != expected:
        raise AssertionError(("alarm", log[-1], expected))
    return Trial(stream, edits, tokens, *log)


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
    print("edits", run.edits, "column length", len(run.stream))
    print("reads", len(run.consumed), "removed origin", run.removed, "alarm", run.alarm)
    around = (run.edits[0][0] if run.edits else
              22*block(args.marker)+6 if args.marker is not None else run.alarm)
    for t in range(max(10, around-16), min(len(run.tokens), around+24)):
        if run.tokens[t] != IDLE:
            print("report", t, "register", run.stream[t-10:t+1], run.tokens[t])
