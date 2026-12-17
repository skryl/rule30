from itertools import product
import unittest

from research.forward_loom_braid.echo.forward_loom_braid_echo import replay, seed


class TestBraidEcho(unittest.TestCase):
    def test_three_input_cells(self):
        base = seed(0, 0, 0, "001")
        self.assertEqual(len(base.left), 155)
        self.assertEqual(base.right, "0")
        self.assertEqual(base.start, 1-1860-310*4)
        for a, b, s in product(range(2), repeat=3):
            row = seed(a, b, s, "001")
            changed = [base.start+i for i, (x, y) in enumerate(zip(base.data, row.data)) if x != y]
            self.assertEqual(changed, [3]*s+[47]*b+[55]*a)

    def test_natural_and_edited(self):
        for a, b, s, u, v, p in product(range(2), repeat=6):
            with self.subTest(case=(a, b, s, u, v, p)):
                trace = replay(a, b, s, "0000111", early=u, late=v, pin=p)
                d = (1-a) & b
                selected = (d ^ u ^ v) | s | p
                self.assertEqual(trace.column45[0], str(d ^ u))
                self.assertEqual(trace.column45[1], "1")
                self.assertEqual(trace.column45[3], "0")
                self.assertEqual(trace.column45[-1], str(d ^ u))
                self.assertEqual(trace.returned, d ^ u ^ v)
                self.assertEqual((trace.live_register, trace.live_pin), (1, s ^ p))
                self.assertEqual(trace.selected, selected)
                self.assertEqual(trace.phase, 1-selected)
                self.assertEqual(trace.gap, 220 if selected else None)
                self.assertEqual(trace.writes, 0 if selected else 4)

    def test_two_ports(self):
        for v, p in product(range(2), repeat=2):
            trace = replay(0, 0, 0, "", late=v, pin=p, backend="python")
            self.assertEqual(trace.gap, 140 if p or v else None)

    def test_nonuniform(self):
        self.assertEqual(replay(1, 1, 0, "1101").gap, 200)
        self.assertIsNone(replay(1, 1, 0, "11001").gap)


if __name__ == "__main__":
    unittest.main()
