"""Read the compact alarms and the permanent site 1 record of a site 3 break."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import PRELUDE, TAIL
from research.quick_stop.free.quick_stop_free import HITS, LATE, receiver
from research.general.rule30.rule30 import Row

WAITING = (0x7C3, 0x578, 0x10F)
TRANSITION = (0x1F0FE9FC3, 0x1E031578, 0x1EBFD110F)
SETTLED = (0x7C3, 0x78, 0x7AF)


def bits(words, n):
    return "".join(str(x >> n & 1) for x in words)


def columns():
    """Return the temporal columns from site zero down to site -147."""
    a, b = 0x7C3, 0x38
    for _ in range(148):
        yield a
        a, b = ((a >> 1) | (a & 1) << 10) ^ (a | b), a


def validate():
    """Check the pulse, both transitions and the western exclusion."""
    west = tuple(columns())
    assert west[1] == 0x1A and west[33] == 0x6FB
    for z in west[1:]:
        assert "111111" not in (f"{z:011b}"[::-1] * 2)
    for positive in (False, True):
        for t, (_, words, _) in enumerate(receiver(positive)[:-1]):
            expected = bits(TRANSITION if positive else WAITING, t)
            assert {f"{z & 7:03b}"[::-1] for z in words} == {expected}
    for t in range(33):
        new = bits(TRANSITION, t)
        assert (new[0] != bits(WAITING, t % 11)[0]) == (t == 15)
        if t >= 16:
            assert new == bits(SETTLED, t % 11)


def armed(z):
    if z < 0 or z % 64 != 14:
        raise ValueError("need 011100 at sites 1 through 6")
    return Row(PRELUDE[::-1]+f"{z:06b}"[::-1], 1-len(PRELUDE), TAIL)


def status(block):
    """The break was strictly before the first sample in this block."""
    if len(block) != 11 or set(block) - {"0", "1"}:
        raise ValueError("expected eleven binary readings of site 1")
    return "0000" in block


def profiles(rows, radius, seen):
    """Index short two-site histories by the site and clock phase they identify."""
    n = radius+15
    for i in range(radius+1):
        digits = "".join("2" if row[i] == "1" else row[i+1] for row in rows)
        for t in range(len(rows)-n+1):
            key = digits[t:t+n]
            assert seen.setdefault(key, (i, t % 11)) == (i, t % 11)


@dataclass(frozen=True)
class Reading:
    break_at: int | None
    high: int | None
    zeros: int | None
    low: int | None
    extra: int | None
    mark: int | None
    remembered_from: int | None


def replay(z=LATE, cycles=136, backend="auto", radius=None, seen=None):
    """Every test uses only row observations of a single autonomous orbit."""
    n = 11*cycles
    if n < 11 or radius is not None and not 0 <= radius <= n-15:
        raise ValueError("expected at least one cycle and a full strip if requested")
    width = max(28, (radius or 0)+2)
    _, raw = sample(armed(z), [(t, -147, 147+width) for t in range(n)], backend)
    rows = [v[147:] for v in raw]
    if radius is not None:
        profiles(rows, radius, seen if seen is not None else {})
    refs = tuple(columns())[1:][::-1]
    west = [bits(refs, t) for t in range(11)]
    assert all(v[:147] == west[t % 11] for t, v in enumerate(raw))
    first = next((t for t in range(0, n, 11)
                  if int(rows[t][7:12][::-1], 2) in HITS), None)
    stop = None if first is None else first+10
    for t, v in enumerate(rows):
        if first is None or t < first:
            expect = bits(WAITING, t % 11)
        elif t < first+16:
            expect = bits(TRANSITION, t-first)
        else:
            expect = bits(SETTLED, t % 11)
        assert v[:3] == expect
    zero, one, three = ("".join(v[i] for v in rows) for i in (0, 1, 3))

    def result(lag, predicate):
        times = [t for t in range(n) if predicate(t)]
        want = None if stop is None or stop+lag >= n else stop+lag
        assert times == ([] if want is None else [want])
        return want

    report = result(0, lambda t: t >= 4 and three[t-4:t+1] == "11101")
    high = result(2, lambda t: raw[t][146:149] == "111")
    zeros = result(3, lambda t: raw[t][146:150] == "0000")
    assert zeros == result(3, lambda t: raw[t][114] == rows[t][2] == "0")
    low = result(4, lambda t: raw[t][146:149] == "100")
    extra = result(5, lambda t: zero[t] != bits(WAITING, t % 11)[0])
    mark = result(6, lambda t: t >= 2 and zero[t-2:t+1] == "010")
    record = [t for t in range(n-10) if status(one[t:t+11])]
    assert record == ([] if stop is None else list(range(stop+1, n-10)))
    return Reading(report, high, zeros, low, extra, mark, record[0] if record else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda x: int(x, 0), default=LATE)
    parser.add_argument("--cycles", type=int, default=136)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--radius", type=int)
    parser.add_argument("--validate", action="store_true")
    args = parser.parse_args()
    if args.validate:
        validate()
        print("Verified the receiver table and western columns.")
    print(replay(args.seed, args.cycles, args.backend, args.radius))


if __name__ == "__main__":
    main()
