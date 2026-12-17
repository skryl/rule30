from unittest import TestCase

from research.copper.loop.copper_loop import placement, prior, replay, source


class TestCopperLoop(TestCase):
    def test_variable_depth(self):
        for n in (0, 1, 3, 30, 301):
            (a, r, t), (z, w, u) = source(n, 0), source(n, 1)
            self.assertEqual(a + "0", z)
            self.assertEqual(r, w)
            self.assertEqual(r, 149+n)
            k = 4+2*r
            self.assertEqual(len(a), k)
            self.assertEqual(t, (1 << (2*k-1)) + 1)
            self.assertGreater(u, t)
            self.assertEqual(t, 1+(1 << (k+301))*(1 << (2*n)))

    def assert_sender(self, direct, tail, backend):
        x, y = (prior(b, direct, tail) for b in (0, 1))
        sites = [x.start+i for i, (p, q) in enumerate(zip(x.data, y.data)) if p != q]
        self.assertEqual(sites, [30])
        self.assertEqual(replay(0, direct, tail, backend)[2], 72)
        self.assertIsNone(replay(1, direct, tail, backend)[2])
        self.assertIsNone(replay(0, direct, tail, backend, veto=True)[2])

    def test_shifted_reference(self):
        for k, witness in enumerate(((-3, 0), (-4, 0), (-6, 0), (-7, 1),
                                     (-13, 0), (-14, 2), (-16, 1), (-18, 0))):
            tap, shift, direct, tail = placement(k)
            self.assertEqual((tap, shift), witness)
            self.assertTrue(direct)
            self.assert_sender(direct, tail, "auto")
            if k == 3:
                self.assertEqual(placement(k), placement(k, "python"))
                self.assert_sender(direct, tail, "python")

    def test_consecutive_zeros(self):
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
            placement(-1)
        with self.assertRaises(ValueError):
            replay(1, False, "0"*79, veto=True)
