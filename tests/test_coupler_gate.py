import random
import unittest
from itertools import islice, product

from research.coupler.gate.coupler_gate import Gate, markers, matches
from research.coupler.study_return.coupler_return import trace
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import chunks, initial


def words(maximum):
    for n in range(1, maximum+1):
        for w in product("01", repeat=n):
            yield "".join(w)


def expected(p, w, limit):
    t = half = 0
    while w and t+1 < limit:
        if half:
            yield t
            t += 20*len(w)+8*(len(p)-1)*w.count("1")
            v = "".join(p if bit == "1" else "0" for bit in w[1::2])
        else:
            t += 20*len(w)
            v = w[::2]
        half = (half+len(w)) % 2
        w = v


class GateTests(unittest.TestCase):
    def test_stream(self):
        rng = random.Random(30)
        heads = rng.choices([0, 1], k=20000)
        for scale in (2, 16, 32):
            gate = Gate(scale)
            actual = [j for j, v in enumerate(heads) if gate.push(v)]
            self.assertEqual(actual, matches(scale, heads))
            self.assertLessEqual(len(gate.pending), 32*scale+3)

    def test_boundaries(self):
        for p in words(3):
            for w in words(4):
                heads = [int(x[0]) for i, x in islice(trace(p, w), 800) if x]
                self.assertEqual(markers(heads), list(expected(p, w, len(heads))))

    def test_literal_handoff(self):
        for kind, flag in (("localStep", False), ("broadcast", True), ("halt", False)):
            a = Layout((Row(kind, flag, (0,), (0,)),))
            v = "".join(chunks(initial(a, (0,)), a.literal()))
            while len(v) % 2 == 0:
                v = v[::2]
            # Input to the last halving. Its Y generation followed by
            # the new X generation, aligned to the ordinary phase zero.
            y = "".join(("001000000000", "000100000000")[int(b)] for b in v)
            x = "".join(("10000000", "01000000")[int(b)] for b in v[::2])
            heads = list(map(int, y+x))
            self.assertEqual(markers(heads), [len(y)])
            gate = Gate(a.B)
            got = [j for j, b in enumerate(heads) if gate.push(b)]
            self.assertEqual(got, [len(y)+256*a.B+25] if kind == "halt" else [])
