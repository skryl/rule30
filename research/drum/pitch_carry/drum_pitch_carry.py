"""Check a two-bit Pitch recurrence and independent single-lamp trials."""

from argparse import ArgumentParser

from research.drum.latch.drum_latch import PACKETS
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


TURN = 153202
# Index 2*r+t. These 15-turn exits are part of the initial row.
EXITS = (
    (152104, 268076, 153202, 335486, 512740, 147385, 357246, 368919,
     153519, 273147, 361555, 140436, 24232, 335262, 368609),
    (153490, 212080, 153202, 153202, 335486, 512740, 147385, 357246,
     368919, 216154, 434857, 368204, 284538, 435322, 455822),
    (151769, 66314, 153202, 153202, 335486, 512740, 147385, 357246,
     368919, 216154, 434857, 368204, 284538, 435322, 455822),
    (152117, 88974, 153202, 335486, 512740, 147385, 357246, 368919,
     216154, 153277, 488545, 491625, 105298, 94238, 368609),
)


def alternating(slots):
    return tuple((j % 2, 1) for j in range(slots))


def instructions(size, policy):
    if size < 2 or not policy:
        raise ValueError("expected size at least two and a nonempty policy")
    result = []
    for r, t in policy:
        if r not in (0, 1) or t not in (0, 1):
            raise ValueError("expected binary selectors and toggles")
        result.extend((TURN,)*(60*size-15) + EXITS[2*r+t])
    return tuple(result)


def seed(q, b):
    if q not in (0, 1) or b not in (0, 1):
        raise ValueError("expected binary carry and pin")
    return 1097 + 2048*b + 4096*PACKETS[q]


def install(size, q, b, policy, left="0", right="0"):
    """Build a finite prefix. Neither input chooses the control tape."""
    start = seed(q, b)
    tape = strip(instructions(size, tuple(policy)))
    return Row(tape + f"{start:020b}"[::-1], -12-len(tape), left, right)


def next_pair(r, t, q, b):
    return q ^ (t & b), b & (r == q)


def replay(size, q, b, policy, backend="auto", left="0", right="0", *, trials=True):
    """First run a plain orbit. Each diagnostic run toggles one lamp."""
    policy = tuple(policy)
    row = install(size, q, b, policy, left, right)
    width = 20*size
    count = width*len(policy)
    controls = [(13*k, -31-6*k, 19) for k in range(3*count)]
    cells = [(39*k, -12-18*k, 20) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(cells + lamps + controls)
    name, data = sample(row, windows, backend)
    raw = {loc: int(word[::-1], 2) for loc, word in zip(windows, data)}
    if tuple(raw[u] for u in controls) != instructions(size, policy):
        raise AssertionError("a raw command changed")
    boundaries = cells[::width]
    observed = []
    for j, u in enumerate(boundaries):
        a = raw[u]
        s = PACKETS.index(a >> 12)
        pin = a >> 11 & 1
        if s > 1 or a != seed(q, b):
            raise AssertionError(("boundary mismatch", j, u, a, seed(q, b)))
        observed.append((s, pin))
        if j == len(policy):
            break
        for i in range(width-5):
            k = j*width+i
            v = raw[cells[k]]
            phase = PACKETS.index(v >> 12)
            if v % 4096 != 1097 + (2048*b if i == 0 else 0):
                raise AssertionError(("pin or guard mismatch", j, i))
            ubit = v >> 11 & 1
            lit = raw[lamps[k]]
            if lit != (not ubit and phase == 4):
                raise AssertionError(("lamp mismatch", j, i))
            nxt = (0, 1, 4, 3, 2)[phase] if ubit else (phase+3) % 5
            if raw[cells[k+1]] != 1097 + 4096*PACKETS[nxt]:
                raise AssertionError(("phase mismatch", j, i))
            if i % 5 in (2, 4) and lit != (b and (2 if q else 4) == i % 5):
                raise AssertionError(("Pitch column mismatch", j, i))
        r, t = policy[j]
        if raw[lamps[j*width+(2 if r else 4)]] != (raw[boundaries[j+1]] >> 11 & 1):
            raise AssertionError(("physical feedback mismatch", j))
        q, b = next_pair(r, t, q, b)
    checks = 0
    if trials:
        for j, (r, t) in enumerate(policy):
            pair = observed[j]
            # The phase-3 low and phase-4 high form a reversible pair.
            high, low = (r, 1), (1-r, r)
            if pair not in (high, low):
                continue
            for i in range(2 if r else 4, width-5, 5):
                lamp = lamps[j*width+i]
                _, changed = sample(row, boundaries[j+1:], backend, flip=lamp[:2])
                q, b = low if pair == high else high
                for pos, word in enumerate(changed, start=j):
                    q, b = next_pair(*policy[pos], q, b)
                    if int(word[::-1], 2) != seed(q, b):
                        raise AssertionError(("intervention mismatch", lamp, pos+1))
                checks += 1
    return name, count, observed, checks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--carry", type=int, default=0)
    parser.add_argument("--pin", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--ordinary-only", action="store_true")
    args = parser.parse_args()
    print("backend, blocks, boundary (carry, pin) pairs, single-flip trials")
    print(replay(args.size, args.carry, args.pin, alternating(args.slots),
                 args.backend, trials=not args.ordinary_only))
