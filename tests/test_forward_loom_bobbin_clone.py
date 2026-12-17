from unittest import TestCase

from research.forward_loom_bobbin.clone.forward_loom_bobbin_clone import alphabet, census, inspect, meter, seeds, trace
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import clock, drive


class TestClone(TestCase):
    def test_census(self):
        self.assertEqual([census(k) for k in range(1, 5)], [
            (1, 1, 0, 3, 3, 1),
            (8, 6, 2, 5, 19, 2),
            (50, 38, 6, 34, 1290, 22),
            (288, 254, 22, 58, 26583, 126),
        ])

    def test_terminal_weights(self):
        codes = set()
        for k in range(1, 5):
            for _, _, _, q, w in seeds(k):
                t = trace(q, w)
                if t.word:
                    codes.add(t.phases)
        self.assertEqual(len(codes), 30)
        self.assertEqual({s for s in codes if meter(s).fast},
                         {(3, 4, 3, 4), (4, 3, 4, 3)})
        for s in codes:
            fast, weights = meter(s)
            self.assertNotIn(3, alphabet(s))
            for r in alphabet(s):
                q, y = drive(s, (r,))
                self.assertEqual(q, s)
                self.assertTrue(alphabet(s).issuperset(y))
                out = sum(weights[d] for d in y)
                self.assertGreater(weights[r], 0)
                if fast:
                    self.assertLess(2*weights[r], out)
                    self.assertLess(out, 3*weights[r])
                else:
                    self.assertLess(out, 2*weights[r])

    def test_sharp_bound(self):
        s = (4, 4, 2, 3)
        q, out = drive(s, (0,))
        y = out[1:]
        self.assertEqual(inspect(s, (0,)).generations, 58)
        for _ in range(57):
            q, y = drive(q, y)
        self.assertEqual((q, y), ((0, 0, 3, 0), (3,)))
        self.assertEqual(drive(q, y), ((1, 0, 3, 0), ()))

    def test_actual_closure(self):
        for bits in ("", "01", "010011"):
            t = inspect(PHASES, clock(bits))
            self.assertTrue(t.closes)
            self.assertEqual(t.word, ())
        spur = inspect((3, 4), (4,))
        self.assertEqual(spur.word, (1,))
        self.assertFalse(spur.closes)
        with self.assertRaisesRegex(ValueError, "extend"):
            inspect((0,), (3,))
        with self.assertRaisesRegex(ValueError, "phases"):
            inspect((0,)*5, (1,))

    def test_suffix_matches_direct_orbit(self):
        for s, w in [((2, 4, 4), (1,)), ((3, 4), (4,)), ((4, 4, 2, 3), (0,))]:
            q, out = drive(s, w)
            y = out[len(w):]
            for _ in range(12):
                w = out
                q, y = drive(q, y)
                out = w+y
                self.assertEqual(drive(s, w), (q, out))
