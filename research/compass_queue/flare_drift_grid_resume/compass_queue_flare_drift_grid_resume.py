"""One-cell diagnostics on the displayed low or on an earlier high."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_drift_grid_both.compass_queue_flare_drift_grid_both import BEAT, RULES, date, first_end, install, replay, state
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Result:
    change: tuple
    raw: str
    original: int | None
    first: int
    commands: tuple


def read(grid, m):
    """Probe a single row including the +4 flag on a newly created pulse."""
    for q, packet in enumerate(grid):
        if packet[0] == "0":
            phase = int(packet[2] == packet[4] == "1")
            return state(m, q, (q+phase) % 2 == m % 2)
    raise AssertionError("missing low")


def change(word, j, q, backend="auto"):
    """Flip one raw cell on command j. No more changes are made."""
    if min(j, q) < 0:
        raise ValueError("use nonnegative coordinates")
    ordinary = replay(word, backend)
    if ordinary.empty is not None and j+q > ordinary.empty:
        raise ValueError("do not edit behind the first low")
    when = date(j)
    where = 2+429*q
    late = j+q == ordinary.empty
    due = date(j+q)+11*late
    end = due+11
    decode = not late and q <= 7*(len(word)//2-1)+6
    windows = [(t, 2, 1) for t in range(end+1)]
    windows.append((when, where, 5))
    if decode:
        windows.extend((date(j+r), 2+429*k, 5) for r in range(q+1) for k in range(q+1))
    windows = sorted(set(windows))
    _, values = sample(install(word), windows, backend, flip=(when, where))
    cells = dict(zip(windows, values, strict=True))
    raw = cells[when, where, 5]
    if raw[0] != ("0" if late else "1"):
        raise AssertionError("unexpected old contact")

    # sample returns the old value on the changed row. Lean's splice
    # includes the replacement on that row, even if it is at site 2.
    cells[when, where, 5] = str(1-int(raw[0]))+raw[1:]
    if where == 2:
        cells[when, 2, 1] = cells[when, where, 5][0]
    column = "".join(cells[t, 2, 1] for t in range(end+1))
    alarm = first_end(column, "00")
    if alarm != due or column[:due] != (BEAT*(due//11+1))[:due]:
        raise AssertionError((alarm, due))
    commands = []
    if decode:
        for r in range(q+1):
            t = date(j+r)
            digits = (cells[t, 2+429*k, 5] for k in range(q+1))
            commands.append((t, *read(digits, len(word)//2-1)))
    return Result((when, where), raw, ordinary.first, alarm, tuple(commands))


def generated(m, i, mark, j, backend="auto"):
    """Restart from the first wholly generated queue on an unmarked orbit."""
    if not 0 <= i <= m or mark not in ("10", "11"):
        raise ValueError("choose a pair 0..m and mark 10 or 11")
    q = 3*m+2*i+(1 if mark == "10" else 4)
    result = change("01"*(m+1), j, q, backend)
    tape = "01"*i+mark+"01"*(m-i)
    for k in range(2*m+2):
        tape = tape[1:]+(RULES[k % 2] if tape[0] == "1" else "")
    for r, (t, phase, visible) in enumerate(result.commands):
        if (phase, visible) != (r % 2, tape) or bool(tape) != (r < q):
            raise AssertionError((r, t, phase, visible, tape))
        if tape:
            tape = tape[1:]+(RULES[r % 2] if tape[0] == "1" else "")
    return result


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("m", type=int)
    cli.add_argument("i", type=int)
    cli.add_argument("mark", choices=("10", "11"))
    cli.add_argument("j", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    result = generated(args.m, args.i, args.mark, args.j, args.backend)
    print(f"Flip tick/site {result.change}, pre-edit sites {result.raw}")
    for r, (t, phase, tape) in enumerate(result.commands):
        print(f"{r:4d} {t:8d} {phase} {tape or 'empty'}")
    print(f"First 00 at site 2 = {result.first}")
