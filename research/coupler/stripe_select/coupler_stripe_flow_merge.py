"""Compile and independently replay a merger of self-timed CNOT chains."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import word
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


SEED = word(1, 1, 1)


@dataclass(frozen=True)
class Plan:
    # Initial data starts one ray west of the source and runs west, never east.
    source: int
    early: int
    late: int
    data: str
    count: int
    tick: int

    def initial(self):
        pad = -self.source if self.data else 0
        patch = self.data[::-1] + "0" * pad + f"{SEED:032b}"[::-1]
        return Row(patch, 32 - len(patch))


def ray(p, q, bits):
    """Packed time column with initial bit zero and eastern histories p,q."""
    v = ((p | q) << 1) & bits
    shift = 1
    while shift < bits.bit_length():
        v ^= (v << shift) & bits
        shift *= 2
    return v


def after(history, t):
    """One tick after the first zero from t onwards."""
    suffix = history >> t
    return t + (suffix ^ (suffix + 1)).bit_length()


def compile_pair(source, early, late, *, ticks, layers):
    """Fast heuristic. A miss within the budgets says nothing about existence."""
    if source >= -1 or not 0 <= early <= late < ticks or layers < 1:
        raise ValueError("need a negative source below -1 and ordered launch ticks")
    if early == late:
        return Plan(source, early, late, "", 0, early)
    mask = (1 << ticks) - 1
    p = q = unchanged = 0
    a, b = early, late
    data = []
    for site in range(31, source + 1 - layers, -1):
        v = ray(p, q, mask)
        if site >= source:
            bit = SEED >> site & 1 if site >= 0 else 0
        else:
            # Prefer an immediate late exit. Break up ties with a common
            # wait only when it does not increase the separation.
            bit = v >> b & 1
            if unchanged >= 3 and (v >> a & 1) == bit:
                other = v if bit else v ^ mask
                if after(other, a) - a >= after(other, b) - b:
                    bit ^= 1
            data.append(str(bit))
        p, q = v ^ (mask if bit else 0), p
        if site > source + 1:
            continue
        na, nb = after(p, a), after(p, b)
        if nb >= ticks:
            raise ValueError("tick budget reached")
        if not a < na <= nb or not b < nb:
            raise AssertionError("arrival order")
        if na == nb:
            return Plan(source, early, late, "".join(data), source + 2 - site, na)
        unchanged = unchanged + 1 if nb - na == b - a else 0
        a, b = na, nb
    raise ValueError("layer budget reached")


def windows(plan, starts, extra):
    """Propose narrow space-time windows by a second, forward-only computation."""
    lo = plan.source - plan.count - extra - 2
    x = int(cone(plan.initial(), lo, 32)[::-1], 2)
    sites = [plan.source] * len(starts)
    for t in range(plan.tick + extra + 1):
        for n, start in enumerate(starts):
            if t >= start:
                i = sites[n]
                yield t, t + i - 1, 4
                if not (x >> (i + 1 - lo) & 1):
                    sites[n] -= 1
        x ^= (x >> 1) | (x >> 2)


def scan_windows(s):
    return [(s - 2048 + 15, s - 2048 + 16, 1), (s, s - 32, 34), (s, s + 3, 29)] + [
        (s + v, s - v - 1, 9) for v in range(8)
    ]


def launch(raw, s):
    prev, frame, tag, *chain = (raw[k] for k in scan_windows(s))
    if tag != TAG:
        raise AssertionError("missing launch")
    return check(s, prev, frame, chain)


@dataclass(frozen=True)
class Report:
    backend: str
    starts: tuple
    replies: tuple
    tick: int
    site: int
    transfers: int
    after: int


def replay(plan, starts, extra=64, backend="auto", *, scans=()):
    """Replay all steps at raw physical sites, without diagnostic interventions."""
    if not starts or min(starts) != plan.early or max(starts) != plan.late or extra < 0:
        raise ValueError("include both endpoints and a nonnegative extension")
    if scans and len(scans) != len(starts):
        raise ValueError("one scan per launch")
    probes = set(windows(plan, starts, extra))
    for s in scans:
        probes.update(scan_windows(s))
    probes = sorted(probes)
    engine, found = sample(plan.initial(), probes, backend)
    raw = dict(zip(probes, found))
    paths = []
    replies = []
    for n, start in enumerate(starts):
        site = start + plan.source
        count = 0
        waiting = False
        path = []
        if scans:
            rec = launch(raw, scans[n])
            if (rec.depth, rec.start + rec.delay + 3 + rec.side) != (-plan.source, start):
                raise AssertionError(("wrong address or tick", rec))
        for t in range(start, plan.tick + extra + 1):
            a, b, c, d = map(int, raw[t, site - 1, 4])
            if t == start:
                replies.append(b)
                if scans and b != rec.new:
                    raise AssertionError("launch value")
            elif any(want is not None and want != got
                     for want, got in zip(expected, (a, b, c))):
                raise AssertionError(("physical step", start, t, site))
            if t == plan.tick and (site != t + plan.source - plan.count or
                                   count != plan.count or waiting):
                raise AssertionError(("wrong meeting", start, t, site, count))
            if t >= plan.tick:
                path.append((site, count, a, b, c, d))
            if not waiting:
                pair = a ^ b
            if a ^ b != pair:
                raise AssertionError("waiting changed XOR")
            waiting = bool(c)
            if c:
                site += 1
                expected = (a ^ 1, b ^ 1, None)
            else:
                count += 1
                expected = (None, pair, b ^ d)
        paths.append(path)
    if any(path != paths[0] for path in paths):
        raise AssertionError("diverging shared path")
    return Report(engine, tuple(starts), tuple(replies), plan.tick, paths[0][0][0],
                  plan.count, paths[0][-1][1] - plan.count)


def compare(depth, backend="auto"):
    if depth == 5:
        scans, delay, ticks, layers = (4096, 12288), 6, 36000, 19500
    elif depth == 7:
        scans, delay, ticks, layers = (8192, 24576, 40960), 7, 115000, 69000
    else:
        raise ValueError("choose depth five or seven")
    starts = tuple(s + delay for s in scans)
    plan = compile_pair(-depth, starts[0], starts[-1], ticks=ticks, layers=layers)
    return replay(plan, starts, 2048, backend, scans=scans)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for depth in ((5, 7) if args.full else (5,)):
        print(compare(depth, args.backend), flush=True)
