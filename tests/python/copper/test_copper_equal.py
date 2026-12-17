from unittest import TestCase

from research.copper.equal.copper_equal import replay, source
from research.copper.loop.copper_loop import placement


class TestCopperEqual(TestCase):
    def test_single_bit_branch(self):
        for n in (0, 1, 3, 25, 100):
            (x, a, c, t), (y, b, d, u) = source(n, 0), source(n, 1)
            self.assertEqual(len(x), len(y))
            self.assertEqual([j for j in range(len(x)) if x[j] != y[j]], [1])
            self.assertEqual((a, b, c), (9, 9, 27))
            self.assertEqual(d, 15 + 3*(1 << (len(x)+1)))
            self.assertEqual(t, (1 << (2*len(x))) - 1)
            self.assertGreater(u, t)

    def assert_sender(self, direct, tail, backend):
        active, quiet = (replay(b, direct, tail, backend) for b in (0, 1))
        veto = replay(0, direct, tail, backend, veto=True)
        self.assertEqual(active[1] ^ quiet[1], 1 << 30)
        self.assertEqual((active[2], quiet[2], veto[2]), (73, None, None))
        self.assertEqual(quiet[1] ^ veto[1], 0 if direct else 3 << 28)

    def test_actual_reference(self):
        for k in range(8):
            _, _, direct, tail = placement(k)
            self.assert_sender(direct, tail, "auto")
            if k == 5:
                self.assert_sender(direct, tail, "python")

    def test_fallback(self):
        for suffix in ("", "1"*40, "1011000100"*15):
            before = [0]*81 + list(map(int, suffix)) + [0, 0]
            tail = "".join(str(a ^ (b | c)) for a, b, c in zip(before, before[1:], before[2:]))
            self.assert_sender(False, tail, "auto")
        self.assert_sender(False, "0"*79, "python")

    def test_invalid(self):
        for n, b in ((-1, 0), (0, 2)):
            with self.assertRaises(ValueError):
                source(n, b)
        with self.assertRaises(ValueError):
            replay(1, False, "0"*79, veto=True)
