"""Read one physical Rule 30 cell per ordinary tick on a signed tape."""
import argparse
from typing import NamedTuple

from research.double_relay.frame.double_relay_frame import Frame, _mask, install
from research.double_relay.guard.double_relay_guard import _number, _step
from research.general.orbits.orbits import cone


class Entry(NamedTuple):
    tick: int
    site: int
    gate: int
    digit: int | None
    samples: str


def decode(bits):
    """Six samples, oldest first. A matching window ends before the gate."""
    if len(bits) != 6 or bits[1]+bits[3:] != "1001":
        return None
    a, b = int(bits[0]), int(bits[2])
    return 2*(a ^ b) + 1-b


def reader(start, sample):
    """Read each tick exactly once, stopping on the first terminal marker."""
    s, t = start, 0
    while True:
        q = sample(t, s)
        z = str(sample(t+1, s-11))
        if z == "1":
            yield Entry(t, s, q, None, z)
            return
        u = t+1
        while (d := decode(z[-6:])) is None:
            u += 1
            z += str(sample(u, s-11))
        yield Entry(t, s, q, d, z)
        t, s = u+1, s-9


def scan(row, *, flips=()):
    """Supply only the requested cell. Rebuild larger exact cones as needed.

    Optional sign edits take place just after the stated sample.
    """
    if not row.data.endswith("1") or row.right != "0":
        raise ValueError("expected a finite patch ending at the rightmost one")
    edits = dict(flips)
    hi = row.start+len(row.data)
    lo, raw, tick = hi, 0, 0

    def sample(t, s):
        nonlocal tick, raw, lo
        if s < lo+t or any(j < lo+u for u, j in edits.items() if u <= t):
            lo = min(s-t, lo-128, 2*lo-hi, *(j-u for u, j in edits.items()))
            raw, tick = int(cone(row, lo, hi)[::-1], 2), 0
        while tick < t:
            if tick in edits:
                raw ^= 1 << (edits[tick]-lo-tick)
            raw = _step(raw)
            tick += 1
        return _number(raw, s-lo-t)

    return reader(hi-2, sample)


def _fields(entries):
    """Recover the masked role and the extra mode of each 11-digit group."""
    group = []
    for e in entries:
        if e.digit is None:
            if group:
                raise ValueError("incomplete Fold record")
            return
        group.append(e)
        if len(group) == 11:
            code, pre = 0, ()
            for a in group[:3]:
                code = 2*code+((a.digit >> 1) ^ _mask(pre))
                pre += (a.digit,)
            f = group[0]
            mode = int(group[2].digit != group[3].digit)
            yield f, code, mode
            group.clear()


def frames(entries):
    """Decode the eight Fold roles from the digit stream in constant space."""
    for f, code, _ in _fields(entries):
        yield Frame(f.tick, f.site, code, f.gate)


def paired(entries):
    """Decode the independent X,Y installation for both instruction tables."""
    from research.double_relay.frame_pair.double_relay_frame_pair import Frame as PairFrame
    from research.double_relay.slope.double_relay_slope import Frame as RateFrame

    for f, code, mode in _fields(entries):
        first = PairFrame(f.tick, f.site, code + 8*mode, f.gate)
        yield first, RateFrame(*first)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("y", type=int)
    p.add_argument("--digits", action="store_true")
    args = p.parse_args()
    es = scan(install(args.y).row)
    for item in es if args.digits else frames(es):
        print(item)


if __name__ == "__main__":
    main()
