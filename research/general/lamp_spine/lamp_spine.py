"""Follow a chain of changing data sites through successive low returns."""
import argparse
from dataclasses import dataclass

from research.general.lamp_loop.lamp_loop import date, require
from research.general.lamp_miss.lamp_miss import check
from research.general.lamp_rail import lamp_rail as rail
from research.general.lamp_spine.spine_table import select, stored
from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.quick.activity.quick_activity import seed


@dataclass(frozen=True)
class Link:
    tick: int
    source: int
    receiver: int
    write_tick: int
    bit: int
    hit: bool
    upcoming: bool


def listen(row, start, through, backend):
    readings = rail.sample(row, start, through-start+1, backend)
    return next((start+i for i, value in enumerate(readings) if rail.hit(value)), None)


def trace(row, hit, rounds, backend="auto"):
    """One uninterrupted orbit. Compare from copies of individual rows."""
    if rounds < 1 or hit < 0:
        raise ValueError("expected a nonnegative hit and at least one pass")
    # The extra cells provide full cones for diagnostic copies through
    # their 25th tick, without changing any input to the ordinary run.
    windows = [(t, -42, 77) for t in range(hit, hit+8*rounds+26)]
    wide = orbits.sample(row, windows, backend)[1]
    rows = [v[25:62] for v in wide]  # Sites -17 through 19
    require(rail.hit(rows[0]), hit, "initial literal")
    require(rows[8][18:20] == "00", hit+8, "first reset")
    links = []
    source = 1
    bank = stored()
    for n in range(rounds):
        k = 8*(n+1)
        t = hit+k
        current = rows[k]
        # The reader sees only the current positive 19 cells and its
        # previous site number. It does not see any later rows.
        x = int(current[18:][::-1], 2)
        target = select(bank, x, 1 << (source-1)).bit_length()
        require((source == 1) == (current[18] == "0"), t, "sender")
        low = rail.hit(current)
        require((target == 1) == low, t, "return")
        value = rows[k+8][17+target]
        changes = [i for i in range(1, 8) if rows[k+i][17+target] != value]
        require(changes, t, "unchanged receiver")
        write = t+1+changes[-1]
        other = rail.sample(Row(wide[k], -42), 0, 26, backend, ((0, source),))
        require(other[8][17+target] != value, t, "broken dependence")
        require(other[7][17:20] == "001" and other[8][18:20] == "11", t, "rejoin")
        actual = [q[11:] for q in rows[k:k+26]]
        compared = [q[11:] for q in other]
        if low:
            require(3 <= source <= 5 and not rail.hit(other[0]), t, "literal edit")
            require(rows[k+7][17:20] == "000" and rows[k+8][18:20] == "00", t, "low")
            date(actual, 1, 16)
            date(compared, 1, 8)
        upcoming = rail.hit(rows[k+8])
        if upcoming:
            require(not rail.hit(other[8]), t, "earlier edit")
            check(actual, 0, 1)
            check(compared, 0, 0)
            date(actual, 9, 16)
            date(compared, 9, 8)
        links.append(Link(t, source, target, write, int(value), low, upcoming))
        source = target
    observed = [hit+i for i, v in enumerate(rows[:8*(rounds+1)]) if rail.hit(v)]
    require(observed == [hit]+[r.tick for r in links if r.hit], hit, "extra literal")
    dates = observed+[hit+8*(rounds+1)]
    require(all(v-u <= 1208 for u, v in zip(dates, dates[1:])), hit, "missed hit")
    return links


def replay(word, rounds, join=0, backend="auto"):
    if join < 0:
        raise ValueError("negative join time")
    row = seed(word)
    first = listen(row, join, join+1207, backend)
    require(first is not None, join, "no starting hit")
    return trace(row, first, rounds, backend)


def remote(n, g, a, b, suffix, rounds, join=0, backend="auto"):
    if join < 0 or rounds < 1:
        raise ValueError("invalid join time or number of rounds")
    end = max(join, 4263+70*n)+1207
    # Supply the physical western background through the entire cone.
    count = end+8*rounds+90
    z, zero, station = rail.relay.seed(n, g, a, b, suffix, count)
    row = Row(f"{z:b}"[::-1], -zero-station)
    first = listen(row, join, end, backend)
    if not (g >> (a+2*b) & 1):
        require(first is None, join, "false input fired")
        return []
    require(first is not None, join, "true input missed")
    return trace(row, first, rounds, backend)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--word", type=lambda s: int(s, 0), default=3)
    ap.add_argument("--rounds", type=int, default=16)
    ap.add_argument("--join", type=int, default=0)
    ap.add_argument("--remote", nargs=4, type=int, metavar=("N", "G", "A", "B"))
    args = ap.parse_args()
    if args.remote:
        result = remote(*args.remote, 1, args.rounds, args.join)
    else:
        result = replay(args.word, args.rounds, args.join)
    print("Tick  From  To  Last write  Value  Hit now  Hit next")
    for r in result:
        print(f"{r.tick:4}  {r.source:4}  {r.receiver:2}  {r.write_tick:10}  "
              f"{r.bit:5}  {int(r.hit):7}  {int(r.upcoming):8}")
