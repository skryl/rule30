"""Compare all long schedules and replay actual short-period updates."""
from research import REPO_ROOT
from pathlib import Path
import re
import unittest

from research.forward.balance import forward_balance as m
from research.forward.reach.forward_reach import program
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct


class ForwardBalance(unittest.TestCase):
    def test_all_schedules(self):
        # Regenerate all dates from the two actual 38-cell controller rows.
        src = REPO_ROOT / "Rule30" / "ForwardBalanceTableA.lean"
        table = src.read_text(encoding="utf-8").split("def schedule")[0]
        schedule = [tuple(map(int, d)) for d in re.findall(
            r"⟨(\d+),(\d+),(\d+),(\d+)⟩", table)]
        self.assertEqual(len(schedule), 512)
        for extra in range(32):
            for u in range(16):
                s = m.far(1, extra, u)
                code = 16*((s.site-38) % 2)+s.flight % 16
                self.assertEqual(schedule[16*code+u], tuple(
                    t-s.flight for t in (s.load, s.write, s.test, s.finish)))
                self.assertLessEqual(s.finish-s.flight, 1539)

    def test_double_return(self):
        for u in range(16):
            for v in range(8):
                self.assertEqual(m.mode_step(u, m.mode_step(u, v)), v ^ (4*m.twice(u)))
                w = bits(v, 3)
                a, b, c = w
                r, q, s = m.balance(w, m.twice(u))
                self.assertEqual((r, q), (1-a, b))
                if m.twice(u):
                    self.assertEqual(r+2*s, (a+2*c+(1 if b else -1)) % 4)
                else:
                    self.assertEqual(s, c ^ (1-b))

    def test_directions(self):
        e, s = m.short(1, 18)
        self.assertEqual(e, 18)
        self.assertEqual(s, m.Station(1, 39, 14, 338, 348, 491, 538))
        for b in (0, 1):
            v = m.visits(s, e, (0, b, 0), 5)
            self.assertEqual([r.finish[0]+2*r.finish[2] for r in v],
                             [1, 2, 3, 0, 1] if b else [3, 2, 1, 0, 3])
            self.assertEqual(v[0], v[4])

    def test_enable(self):
        e, s = m.short(0, 18)
        self.assertEqual(s.carry, 0)
        for b in (0, 1):
            v = m.visits(s, e, (1, b, 1), 3)
            self.assertEqual([r.finish[2] for r in v], [1, 1, 1] if b else [0, 1, 0])

    def test_reprogram(self):
        # The second path starts at load with only B changed.
        s = m.search(1, 39, 14)
        x = s.run(program(1, 1), s.load)
        z = x ^ (1 << (s.site+1))
        for _ in range(4):
            a, b, c = s.triple(x)
            self.assertEqual(s.triple(z)[:2], (a, 1-b))
            other = s.triple(z)[2]
            x, z = (s.run(t, 1 << 18) for t in (x, z))
            self.assertNotEqual(c ^ s.triple(x)[2], other ^ s.triple(z)[2])

    def test_far_visit(self):
        for extra, u in ((0, 14), (13, 2), (64, 0)):
            s = m.far(0, extra, u)
            data = bits(extra % 8, 3)
            x = s.install(data)
            r = m.operation(x, s)
            self.assertEqual(r.load, data)
            self.assertEqual(r.finish, m.balance(data, m.twice(u)))
            self.assertEqual(direct(x, s.site, 0), program(0, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for physical replay")
    def test_native(self):
        for s in (m.search(1, 39, 14), m.far(0, 5, 15)):
            x = s.install((0, 0, 1))
            m.check_native(x, s, m.operation(x, s))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            m.far(1, -1, 4)
        with self.assertRaises(ValueError):
            m.far(0, 0, 16)
        with self.assertRaises(ValueError):
            m.search(0, 38, 1)
        with self.assertRaises(ValueError):
            m.search(1, 39, 14, 1)
        s = m.search(1, 39, 14)
        with self.assertRaises(ValueError):
            s.install((2, 1, 0))
        with self.assertRaises(ValueError):
            m.visits(s, 18, (0, 0, 1), 0)


if __name__ == "__main__":
    unittest.main()
