from collections import deque
from unittest import TestCase

from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, SITES, W, frame, rows, seed, sweep
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import step


def expected(bits):
    return tuple("".join(str((g >> (3-int(bits[i:i+2], 2))) & 1) for g in range(16))
                 for i in range(0, len(bits), 2))


class TestGear(TestCase):
    def test_parts(self):
        self.assertEqual(tuple(map(len, W)), (2610, 2551, 2512, 2537))
        for i, p in enumerate(PHASES):
            t, y = step(p, W[i])
            self.assertEqual((t % 5, y), (PHASES[i-1], W[(i+1) % 4]))

    def test_input(self):
        for a in "01":
            u, v = frame(a+"0"), frame(a+"1")
            self.assertEqual((len(u), len(v)), (15365, 15365))
            self.assertEqual([(i, x, y) for i, (x, y) in enumerate(zip(u, v)) if x != y],
                             [(5147, "0", "1"), (15362, "1", "0")])
            for b in "01":
                before = frame(a+b)
                pos = len(step(0, before[:5147])[1])
                self.assertEqual(pos+1, SITES[1 if a == "1" else 7])
                if b == "1":
                    self.assertEqual(step(0, before[0:5148])[1][-5:], "01000")

    def test_return(self):
        for bits in ("", "01", "00011011", "11001101001000"):
            n = len(bits)//2
            q = deque(seed(bits))
            t = sweep(q, 0)
            word = "".join(q)
            self.assertEqual(t, 15365*n+7659)
            for k in range(2):
                for _ in range(4):
                    t = sweep(q, t)
                self.assertEqual(t, 15365*n+7659+(k+1)*(61440*n+30630))
                self.assertEqual("".join(q), word)

    def test_all_gates(self):
        bits = "00011011"
        for k, (t, b, gates) in enumerate(rows(bits, 4)):
            self.assertEqual(t, 69119+276390*k)
            self.assertEqual(b, "0101")
            self.assertEqual(gates, expected(bits))

    def test_erased(self):
        for k, (t, b, gates) in enumerate(rows("01110011", 5, (1, 1))):
            if k <= 1:
                self.assertEqual((t, b, gates), (69119+276390*k, "1101", expected("01110011")))
            else:
                self.assertEqual((t, b, gates), (345509+5+276370*(k-1),
                                                "1001", expected("01100011")))

    def test_errors(self):
        with self.assertRaises(ValueError):
            seed("010")
        with self.assertRaises(ValueError):
            list(rows("01", erase=(1, 0)))
        with self.assertRaises(ValueError):
            list(rows("01", erase=(3, 0)))
