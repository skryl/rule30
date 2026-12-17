"""Unassisted delayed Pitch feedback, one pending pulse at a time."""

from argparse import ArgumentParser

from research.drum.pitch_carry.drum_pitch_carry import TURN, next_pair, seed
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Last twenty commands after the plain turns of the sending slot.
ENTER = (
    (152106, 473004, 152115, 279486, 153202, 153202, 153202, 335486,
     512740, 147385, 332498, 388194, 83607, 90029, 419115, 309085, 424803, 403033, 279114, 398379),
    (152112, 512751, 153202, 151769, 282710, 153202, 153202, 153202,
     335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 142561, 86388, 269595, 126258),
    (152112, 126554, 153202, 153203, 351615, 153202, 153202, 153202,
     335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 142561, 86388, 269595, 126258),
    (153202, 153202, 153193, 170038, 153202, 153202, 153202, 335486,
     512740, 147385, 332498, 388194, 83607, 90029, 419115, 309085, 424803, 403033, 279114, 398379),
)
# Index 2*release + (selector XOR toggle).
DECK = (
    (152106, 473004, 153202, 153202, 153202, 335486, 512740, 147385,
     332484, 368760, 308984, 427192, 440053, 391594, 63576),
    (152950, 382448, 153202, 335486, 512740, 147385, 357246, 368919,
     216154, 434857, 368204, 142561, 86388, 269595, 126258),
    (153202, 153210, 316044, 153202, 153202, 153202, 335486, 512740,
     147385, 357246, 368919, 482120, 82071, 147221, 368609),
    (153202, 152109, 281423, 153202, 153202, 153202, 335486, 512740,
     147385, 357246, 368919, 216154, 55581, 383037, 455822),
)


def affine(size, preload, requests):
    """Requests are (phase, toggle, local block). No payload is read."""
    slot = 0
    for r, t, i in requests:
        if not 0 <= i < 15*size or i % 5 != (2 if r else 4):
            raise ValueError("invalid Pitch sample")
        child = 20*size*slot + i + preload
        yield r, t, child-slot-1
        slot = child


def controls(size, routes):
    """Each tuple is (selector, toggle, number of intervening slots)."""
    if size < 2 or not routes:
        raise ValueError("positive number of routes and size at least two required")
    out = []
    for r, t, wait in routes:
        if r not in (0, 1) or t not in (0, 1) or wait < 1:
            raise ValueError("binary controls and at least one intervening slot required")
        out.extend((TURN,)*(60*size-20) + ENTER[2*r+t])
        for i in range(wait):
            out.extend((TURN,)*(60*size-15) + DECK[2*(i == wait-1)+(r ^ t)])
    return tuple(out)


def install(size, q, b, routes, left="0", right="0"):
    """Finite prefix of the initial stock, with the same two payloads as Carry."""
    initial = seed(q, b)
    west = strip(controls(size, tuple(routes)))
    return Row(west + f"{initial:020b}"[::-1], -12-len(west), left, right)


def replay(size, q, b, routes, backend="auto", left="0", right="0", *, trials=True):
    """Check ordinary delivery and, separately, single-cell interventions."""
    routes = tuple(routes)
    row = install(size, q, b, routes, left, right)
    width = 20*size
    count = sum(w+1 for _, _, w in routes)*width
    cells = [(39*k, -12-18*k, 20) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(cells+lamps)
    name, raw = sample(row, windows, backend)
    values = {loc: int(word[::-1], 2) for loc, word in zip(windows, raw)}
    observed = [("active", q, b)]
    checks = 0
    k = 0

    def trial(where, end, expected):
        _, actual = sample(row, [cells[end]], backend, flip=where)
        if int(actual[0][::-1], 2) != expected:
            raise AssertionError(("intervention mismatch", where, cells[end]))

    for r, t, gap in routes:
        end = k+width*(gap+1)
        if values[cells[k]] != seed(q, b):
            raise AssertionError(("incoming packet or pin", k))
        y, c = next_pair(r, t, q, b)
        for j in range(gap+1):
            m = k+j*width
            if j:
                expected = seed(y, 0)-1097+1605+256*c
                if values[cells[m]] != expected:
                    raise AssertionError(("waiting carry or shadow", m))
                observed.append(("waiting", y, c))
                if trials and y == r ^ t:
                    trial((39*m, -4-18*m), end, seed(y, 1-c))
                    checks += 1
            for i in range(15*size):
                if (values[cells[m+i]] >> 11 & 1) != (b if not i and not j else 0):
                    raise AssertionError(("admission mismatch", m, i))
                if i % 5 in (2, 4):
                    expected = not j and b and (2 if q else 4) == i % 5
                    if values[lamps[m+i]] != expected:
                        raise AssertionError(("sample mismatch", m, i))
        if values[cells[end]] != seed(y, c):
            raise AssertionError(("actual delivery", end))
        if trials and (q, b) in ((r, 1), (1-r, r)):
            pair = (1-r, r) if c else (r, 1)
            for i in range(2 if r else 4, 15*size, 5):
                trial(lamps[k+i][:2], end, seed(*next_pair(r, t, *pair)))
                checks += 1
        k, q, b = end, y, c
        observed.append(("active", y, c))
    return name, count, observed, checks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--preload", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--ordinary-only", action="store_true")
    args = parser.parse_args()
    path = tuple(affine(args.size, args.preload, [(0, 1, 4)]))
    print("backend, blocks, (mode, carry, pin or shadow), separate interventions")
    print(replay(args.size, 0, 1, path, args.backend, trials=not args.ordinary_only))
