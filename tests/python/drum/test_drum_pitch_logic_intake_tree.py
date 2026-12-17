import unittest

from research.drum.pitch_logic_intake_tree.drum_pitch_logic_intake_tree import LAUNCH, MUX, OUTLETS, generations, install, replay
from research.general.orbits.orbits import EXE


class TreeTests(unittest.TestCase):
    def test_generation_addresses(self):
        self.assertEqual(len(LAUNCH), 162)
        self.assertEqual(generations(1, 2), ((0,), (3, 6, 9), (30, 33, 36, 57, 60, 63, 84, 87, 90)))
        for p in (0, 1, 5, 83):
            layers = generations(p, 7)
            for n, layer in enumerate(layers):
                self.assertEqual(len(set(layer)), 3**n)
            s = [i for layer in layers for i in layer]
            self.assertTrue(all(b >= a+2 for a, b in zip(s, s[1:])))

    def test_gate_background(self):
        x, seq, active, _ = install(MUX, 0)
        y, control, marks, _ = install(MUX, 7)
        self.assertEqual((x.start, seq, active), (y.start, control, marks))
        self.assertEqual([x.start+i for i, v in enumerate(zip(x.data, y.data)) if v[0] != v[1]],
                         [15, 54, 92])

    def test_all_mux_inputs(self):
        for u in range(8):
            b = (MUX >> u) & 1
            _, h = replay(MUX, u)
            self.assertEqual([i for i, s in enumerate(h) if s.front], [0, 3, 6, 9] if b else [])
            self.assertEqual([s.data for s in h], [("00"+str(s.front))*3 for s in h])
            self.assertTrue(all(s.reports == "0"*9 for s in h))
            self.assertEqual([h[i].rear for i in (0, 3, 6, 9)], [0, b, 0, b])

    def test_all_three_writable_contacts(self):
        for t, k in enumerate(OUTLETS):
            for b in (0, 1):
                for q in (0, 1):
                    v = 1-b
                    _, h = replay(MUX, b, phase=q, write=(0, k, v), right="1001")
                    self.assertEqual(h[0].data[2::3], str(b)*(t+1)+str(v)*(2-t))
                    self.assertEqual([h[i].front for i in (3, 6, 9)], [v]*3)
                    self.assertEqual(h[1+k].data, ("00"+str(v))*3)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_zero_offset(self):
        x = replay(MUX, 1, offset=0)
        y = replay(MUX, 1, offset=0, backend="scalar", right="1101")
        self.assertEqual(x[1], y[1])
        self.assertEqual([i for i, s in enumerate(x[1]) if s.front], [0, 2, 5, 8])

    def test_invalid(self):
        for p, n in ((0, -1), (-1, 4)):
            with self.assertRaises(ValueError):
                generations(p, n)
        with self.assertRaises(ValueError):
            replay(MUX, 9)
        for w in ((0, 1, 1), (6, 8, 1), (0, 5, 2)):
            with self.assertRaises(ValueError):
                replay(MUX, 0, write=w)


if __name__ == "__main__":
    unittest.main()
