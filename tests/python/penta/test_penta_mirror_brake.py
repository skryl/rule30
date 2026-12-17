"""One ordinary clock drives all sparse mirror stops."""
import unittest

from research.penta.mirror.penta_mirror import COPY, GO, P, WAIT, replay as reference
from research.penta.mirror_brake.penta_mirror_brake import PERIOD, SEED, face, gate, install, orbit, panel, replay, rotate, step


class Brake(unittest.TestCase):
    def test_phase(self):
        phases = orbit()
        self.assertEqual((len(phases), len(set(phases))), (PERIOD, PERIOD))
        self.assertEqual(PERIOD, 78474)
        self.assertEqual(phases[2706], rotate(SEED, 18))
        self.assertEqual(step(phases[-1]), SEED)
        for t in range(0, PERIOD, 791):
            z = phases[t]
            cells = [(z >> i) & 1 for i in range(29)]
            out = sum((cells[i-1] ^ (cells[i] | cells[(i+1) % 29])) << i for i in range(29))
            self.assertEqual(out, step(z))

    def test_mirror(self):
        for d, n, bits in ((2, 1, "10011"), (4, 2, "010"), (2, 3, "1100")):
            self.assertEqual(replay(d, n, bits), reference(d, n, bits))

    def test_universal_posts(self):
        d, n = 9922320, 496116
        posts = install(d, n, 3)
        i = 171152172893538716
        t = 171152172893538724
        self.assertEqual(sorted(posts)[1], i)
        q = posts[i]
        for a in range(P+2):
            result = gate(q, face(orbit()[(t+a) % PERIOD], i))
            self.assertEqual(result, COPY if a == 0 else GO if a == P+1 else WAIT)
        stride = P*(d-1)*PERIOD
        self.assertEqual(stride, 54144572084081622)
        self.assertEqual(panel(i+stride, t+P*(d+1)*PERIOD, P+1, COPY), q)

    def test_bad(self):
        for d, n, bits in ((1, 1, "1"), (3, 1, "1"), (2, 0, "10"), (2, 1, "x")):
            with self.assertRaises(ValueError):
                replay(d, n, bits)
