"""Find a signed conjunction by two passive probes without a supplied address."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_rise_offset import PERIOD, require_runner
from research.coupler.stripe_select.coupler_stripe_rise_pair import verdict
from research.coupler.stripe_select.coupler_stripe_rise_relay import STEPS, depth, field, setup
from research.general.orbits.orbits import cone, suffix
from research.general.rule30.rule30 import Row


def mount(gate, guard, u, z, data):
    """The payload is given in physical order, west to east."""
    if guard <= gate.depth+1 or any(c not in "01" for c in data):
        raise ValueError("provide a guard beyond both pins and a binary payload")
    east = gate.load(u, z, 0)
    return Row(data+"1"+cone(east, 1-guard, 32), -guard-len(data))


def fence(m, backend):
    for r in (m+1, m+2):
        try:
            return setup(r, backend).depth+1
        except ValueError as ex:
            if "skip" not in str(ex):
                raise
    raise AssertionError("two successive single-cell steps")


def decode(first, second):
    """Compare only through the first mark, saving the previous pair verdict."""
    k = next((j for j, raw in enumerate(first) if raw != "11"), None)
    if k is None or k >= len(second):
        raise ValueError("increase the replay horizon")
    if k < 1:
        raise ValueError("missing clock stamp")
    old = first[k][1] == "0"
    live = True
    for j in range(k+1):
        raw = second[j]
        if j == k:
            result = verdict(live, raw, old)
            adjacent = prev if old else verdict(live, raw, True) == "tie"
            return k, old, result, adjacent
        prev = verdict(live, raw, False) == "tie"
        live = live and raw == "11"


@dataclass(frozen=True)
class Trial:
    s: int
    t: int
    first: int
    second: int
    comparison: str
    signal: bool
    contact: int


def replay(row, count, backend="auto"):
    """Replay each round independently. count bounds only the numerical check."""
    require_runner(backend)
    if count < 1:
        raise ValueError("a positive round count is required")
    phase = 1-int(cone(row, 0, 1))
    dates = [(41*(PERIOD << n)-phase, 60*(PERIOD << n)-phase) for n in range(count)]
    windows = []
    for s, t in dates:
        for v in (s, t):
            windows.append(field(v))
            windows.extend((v+k, v-k, 2) for k in range(STEPS))
    engine, values = suffix(row, windows, backend)
    view = dict(zip(windows, values))

    def pairs(v):
        return [view[v+k, v-k, 2] for k in range(STEPS)]

    trace = []
    active = True
    for s, t in dates:
        k, side, decision, signal = decode(pairs(s), pairs(t))
        a, b = depth(view[field(s)]), depth(view[field(t)])
        expect = "second" if a < b else "first" if a > b else "tie"
        if a != 2*k-side or expect != decision or signal != (a == b+1):
            raise AssertionError(("wrong physical verdict", a, b, decision, signal))
        if signal and not active:
            raise AssertionError("an unreachable round reported")
        if (signal or decision == "second") and s+3*k >= t:
            raise AssertionError("a required return was too late")
        active = active and decision == "second"
        trace.append(Trial(s, t, a, b, decision, signal, t+k))
    return engine, trace


def verify(m, backend="auto", data="101100010111"):
    gate = setup(m, backend)
    guard = fence(m, backend)
    results = []
    for u, z in product(range(2), repeat=2):
        row = mount(gate, guard, u, z, data)
        engine, trace = replay(row, m+2, backend)
        signals = [n for n, r in enumerate(trace) if r.signal]
        if signals != ([m] if u and not z else []):
            raise AssertionError(("unexpected alarm", u, z, trace))
        results.append(trace)
    return engine, gate, guard, results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--ranks", type=int, nargs="+", default=[2, 4])
    args = parser.parse_args()
    for rank in args.ranks:
        name, g, j, runs = verify(rank, args.backend)
        print(name, g, "guard", j, "through comparison at", runs[0][-1].t, flush=True)
        print("10 contact", runs[2][rank], flush=True)
