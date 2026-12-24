"""Thin physical votes by local reflection, then follow record contacts."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_rise import loaded
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_track import Event, probe
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


def shuttle(matches, through):
    """Advance by local motion and collisions. Positions serve only for contact."""
    marks = set(matches)
    phase = mirror = origin = cursor = velocity = 0
    launches, turns = [], []
    for t in range(1, through+1):
        origin += 1
        if phase in (2, 4):
            mirror += 1
        phase = (phase+1) % 5
        cursor += velocity
        if velocity < 0 and cursor == mirror:
            turns.append((t, cursor))
            velocity = 2
        elif (velocity == 0 and t in marks) or (velocity > 0 and cursor == origin):
            if t not in marks:
                break
            launches.append(t)
            cursor, velocity = origin, -2
    return launches, turns


def clocks(row, through, backend):
    engine, dates = rays(row, TAG, through, backend, site=3)
    dates = [s for s in dates if s > 0]
    if not dates:
        return engine, []
    _, frames = sample(row, [(s, s-13, 13) for s in dates], backend)
    marks = [s for s, bits in zip(dates, frames)
             if all(bits[-d] == "0" for d in (3, 5, 10, 12, 13))]
    return engine, marks


def follow(row, starts, backend):
    """Short sample windows suffice for the ordinary finite cases here."""
    if not starts:
        return []
    pairs = [(s+d, s-d, 2) for s in starts for d in range(64)]
    _, cells = sample(row, pairs, backend)
    record, side, prior = -14, 0, 0
    stops = []
    for n, s in enumerate(starts):
        contact = None
        for d in range(64):
            t, west = s+d, s-d
            pair = cells[64*n+d]
            if (contact is None and west+side == record+(t-prior)
                    and pair[1] == "1" and (side or pair[0] == "1")):
                contact = t
            if pair != "11":
                if contact is None:
                    break
                side = int(pair[1] == "0")
                record, prior = west+side, t
                stops.append((s, contact, t, record, side))
                break
        else:
            raise AssertionError("increase the finite sample window")
    if not stops:
        return []
    taps = [(t+3+a+d, pos+1+d, 3) for _, _, t, pos, a in stops for d in range(6)]
    _, frames = sample(row, taps, backend)
    result = []
    for n, (s, contact, t, pos, a) in enumerate(stops):
        clip = frames[6*n:6*n+6]
        first = int(clip[0][1])
        wait = next(d for d in range(5) if clip[d][2] == "0")
        second = int(clip[wait+1][0])
        kind = ("same", "next", "skip")[min(2, t-contact)]
        result.append(Event(s, contact, t, 2*(t-s)+1, kind, first, second))
    return result


def replay(through=393216, backend="auto", row=None):
    row = seed(1, 1, 1) if row is None else row
    engine, marks = clocks(row, through, backend)
    launches, turns = shuttle(marks, through)
    reports = follow(row, launches, backend)
    _, full, rejected = probe(row, through, backend)
    if reports != full or launches != [event.launch for event in full]:
        raise AssertionError("shuttle differs from the full observer")
    if sorted(launches+rejected) != marks:
        raise AssertionError("missed clock")
    return engine, reports, turns


def trials(backend="auto"):
    cases = {}
    for bits in product(range(2), repeat=3):
        _, reports, _ = replay(262144, backend, loaded(17, *bits))
        cases[bits] = tuple(reports)
    return cases


def antecedent(target, ticks):
    """Solve right-moving temporal columns from east to west, low bit first."""
    mask = (1 << ticks)-1
    a = b = 0
    result = []
    for bit in reversed(target):
        # The column's changes are a OR b. Suffix XOR against the final bit
        # recovers the entire column, including its tick-zero value.
        col = (a | b) | (int(bit) << ticks)
        shift = 1
        while shift <= ticks:
            col ^= col >> shift
            shift *= 2
        a, b = col & mask, a
        result.append(str(col & 1))
    return "".join(reversed(result))


def overlap(backend="auto"):
    """Prepare a long initial patch, then verify every pair up to the next birth."""
    s = 131072
    high = seed(1, 1, 1).data
    target = "0"*(2*s)+high
    raw = antecedent(target, s)
    if not raw.endswith("0"*14+high):
        raise AssertionError("changed the protected input")
    row = Row(raw, -2*s)
    engine, marks = clocks(row, 2*s, backend)
    if shuttle(marks, 2*s)[0] != [s, 2*s]:
        raise AssertionError("missing launch")
    windows = [(s, -s, len(target))]
    windows.extend((s+d, s-d, 2) for d in range(s))
    _, (launch, *pairs) = sample(row, windows, backend)
    if launch != target or any(pair != "11" for pair in pairs):
        raise AssertionError("first flag did not survive until the second launch")
    return engine, raw.count("1"), (0, 2*s)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=393216)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--overlap", action="store_true", help="also prepare a 262144-bit patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, reports, turns = replay(args.through, args.backend)
    print(engine, "reflections", turns)
    for item in reports:
        print(item)
    if args.trials:
        for bits, (a, b) in trials(args.backend).items():
            print(bits, a.depth, b.kind, b.depth)
    if args.overlap:
        print("overlap", overlap(args.backend))


if __name__ == "__main__":
    main()
