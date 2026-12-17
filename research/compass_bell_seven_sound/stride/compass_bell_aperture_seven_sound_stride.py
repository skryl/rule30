"""Replay the period-13 Stride circuit from raw Rule 30 cones.

The detector checks the same four cells every tick. A separate passive
cursor decodes the queue. Neither the cursor nor a source simulation
sets any input bit in an ordinary run.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET


def read_input(word):
    """Return the pair count and the sole variable input pin."""
    if not word:
        return 0, 0
    m = len(word) // 2
    if word[-1] not in "01" or word[:-1] != "10" * (m - 1) + "1":
        raise ValueError("expected empty or (10)^j 1a with a = 0 or 1")
    return m, int(word[-1])


def seed(word, n, low=0):
    """Pack every cell from low eastward, with a blank high suffix."""
    m, a = read_input(word)
    if n < 0 or low > 0:
        raise ValueError("expected n >= 0 and low <= 0")
    top = 533 * (m + n) + 82
    length = top - low + 1
    block = sum((COLUMNS[-(low + j) % 533] & 1) << j for j in range(533))
    copies = ((1 << (533 * ((length + 532) // 533))) - 1) // ((1 << 533) - 1)
    base = (block * copies) % (1 << length)
    return (base | PACKET << length) ^ (a << (533 * n + 7 - low))


@dataclass(frozen=True)
class Sample:
    time: int
    site: int
    phase: int
    tape: str
    head: int | None
    writes: bool
    delay: int
    move: int


@dataclass(frozen=True)
class Result:
    word: str
    samples: tuple[Sample, ...]
    edit: tuple[int, int] | None
    alarm: int | None
    local_alarm: int | None
    through: int


def read(row, low, b, t):
    """Decode the first marked station and the relative control pins."""
    def inspect(j):
        # x is the eleven bits b+1 through b+11.
        odd = (row >> (j - 2 - low)) & 1
        x = (row >> (j + 1 - low)) & 2047
        vacant = not (x & 8) or bool(x & 2)
        stay = not (x & 16) if odd else bool(x & 192)
        stop = stay or (bool(x & 1024) if odd else vacant)
        return odd, x, vacant, stay, stop

    phase, x, vacant, stay, stop = inspect(b)
    head = (x >> 5) & 1
    if stop:
        tape = str(head) if phase else "" if vacant else f"{head}{(x >> 4) & 1}"
    else:
        d = 0
        while True:
            d += 1
            j = b + 533 * d
            if j > low + row.bit_length() + 533:
                raise ValueError("missing spatial marker")
            odd, _, empty, holds, marked = inspect(j)
            if marked:
                break
        live = holds and not (not odd and empty)
        k = d if live else d // 2
        if not live and d % 2:
            raise ValueError("unexpected packet spacing")
        tape = ("0" if phase else "") + "10" * (k - 1) + "1" + str(int(live))
    delay = (2 if stay else 28) if phase else (11 if stay else 1649)
    move = 0 if phase or stay else 533
    if not tape:
        head, delay, move = None, 0, 0
    elif int(tape[0]) != head:
        raise ValueError("the head pin and spatial tape disagree")
    return Sample(t, b, phase, tape, head, bool(phase and head), delay, move)


def replay(word, n=None, mode="plain", laps=3, limit=None):
    """Use direct Rule 30 updates, stopping at a finite test horizon.

    mode='raise' toggles the head a tick before the final zero.
    mode='pair' or 'single' changes one cell on an indicated later lap.
    Supplying n=0 puts these latter edits at the stationary receiver.
    """
    m, a = read_input(word)
    n = m if n is None else n
    if n < 0 or laps < 0:
        raise ValueError("expected nonnegative n and laps")
    last = 227 + 1677 * m
    b = 533 * n
    if mode == "plain":
        edit = None
    elif mode == "raise" and m and not a:
        edit = (last - 1, b + 6)
    elif mode == "pair" and a:
        edit = (last + 2 + 13 * laps, b + 5)
    elif mode == "single" and a:
        edit = (last + 13 * laps, b + 6)
    else:
        raise ValueError("edit unavailable on this input")
    if limit is None:
        limit = max(259 + 1677 * (m + n), last + 13 * (laps + 3))
    if limit < 0:
        raise ValueError("expected a nonnegative tick limit")
    at, site = 255, 533 * (n - m)
    low = min(site, 0) - limit - 10
    row = seed(word, n, low)
    alarm = local = None
    samples = []
    for t in range(limit + 1):
        if edit and t == edit[0]:
            row ^= 1 << (edit[1] - low)
        # No cursor data is used in either alarm.
        if alarm is None and ((row >> (-3 - low)) & 15) == 4:
            alarm = t
        if local is None and ((row >> (b - 3 - low)) & 15) == 4:
            local = t
        if t == at:
            s = read(row, low, site, t)
            samples.append(s)
            at = t + s.delay if s.tape else None
            site += s.move
        row = (row << 1) ^ (row | (row >> 1))
    return Result(word, tuple(samples), edit, alarm, local, limit)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="101010")
    p.add_argument("--n", type=int)
    p.add_argument("--laps", type=int, default=3)
    p.add_argument("--mode", choices=("plain", "raise", "pair", "single"), default="plain")
    p.add_argument("--limit", type=int)
    args = p.parse_args()
    r = replay(args.word, args.n, args.mode, args.laps, args.limit)
    print("tick  site  phase  tape  append  delay")
    for s in r.samples[:20]:
        print(s.time, s.site, s.phase, s.tape or "ε", "11" if s.writes else "ε", s.delay)
    if len(r.samples) > 20:
        print("further commands", len(r.samples) - 20)
    if r.edit:
        print("one diagnostic flip (tick, site)", r.edit)
    print("checked through tick", r.through)
    print("first 0010 at station 0", r.alarm)
    print("first 0010 at final read site", r.local_alarm)


if __name__ == "__main__":
    main()
