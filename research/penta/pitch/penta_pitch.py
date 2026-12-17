"""One contact per input and a single affine return address.

The raw replay uses the exact finite light cone for one 20R-block
slot. train() iterates sparse positive pulses with external delays.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta.counter.penta_counter import TRANSFER, alphabet, encode
from research.penta.triad.penta_triad import Token, alert, base, emit, toggle
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_device_stream.two_five_device_stream import prefix
from research.two.five_maps.two_five_maps import codes, compile_map


def column(r):
    return 2 if r else 4


def offset(R, r, i, pos):
    return (5*i+column(r))*R+pos


@lru_cache(maxsize=16)
def turns(R, change):
    """No data here. The first pin can receive an external high."""
    if R < 2:
        raise ValueError("need at least two positions")
    end = (0, 1, int(change), 1-int(change), 4)
    reset = tuple(codes(compile_map(end)+compile_map(range(5))*2))
    return SLOTS[0]*(15*R) + reset + SLOTS[0]*(5*(R-2))



def raw(R, q, b, change, backend="auto"):
    """Read both phase tests at all congruent blocks and the exact return."""
    if q not in (0, 1) or b not in (0, 1):
        raise ValueError("packet and pin must be Boolean")
    row = prefix(turns(R, change), q, backend)
    D = 20*R
    probes = [(39*i+8, -18*i-1, 1) for i in range(15*R)]
    windows = [(0, -1, 1), *probes, (39*D, -18*D, 8)]
    mode, bits = sample(row, windows, backend, flip=(0, -1) if b else None)
    if bits[0] != "0":
        raise ArithmeticError("wrong natural input")
    return mode, "".join(bits[1:-1]), PACKETS.index(int(bits[-1][::-1], 2))


class Pitch:
    def __init__(self, p):
        self.p = p
        self.tokens = [Token(l, a) for a in alphabet(len(p))
                       for l in ("base", "relay", "clear")]
        self.R = 5*len(self.tokens)+6
        self.D = 20*self.R
        self.pos = {a: 5*i for i, a in enumerate(self.tokens)}
        self.label = {v: k for k, v in self.pos.items()}
        self.mask = {a: self.schedule(a) for a in self.tokens}


    def schedule(self, a):
        return sorted(offset(self.R, r, i, self.pos[t]) for r in (False, True)
                      for i, t in enumerate(emit(self.p, r, a)))

    def train(self, pc, x, y, generations):
        """Skip zero inputs. The label is decoded from pulse position only."""
        initial = base(encode(pc, x, y))
        N = self.R*len(initial)
        arrivals = [self.R*i+self.pos[t] for i, t in enumerate(initial)]
        q = False
        for _ in range(generations):
            new, hits, word = [], [], []
            for j in arrivals:
                a = self.label[j % self.R]
                word.append(a)
                k = self.D*j
                for h in self.mask[a]:
                    if h % 5 == column(q):
                        new.append(N+k+h)
                if alert(self.p, a) and not q:
                    hits.append(k+4)
                q ^= toggle(self.p, a)
            yield tuple(word), q, tuple(hits), tuple(new)
            arrivals = new


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    args = parser.parse_args()
    m = Pitch(TRANSFER)
    print("R", m.R, "D", m.D)
    for i, (w, q, hits, out) in enumerate(m.train(0, args.x, 0, 5*args.x+7)):
        print("generation", i, "active", len(w), "carry", int(q), "reports", len(hits))
