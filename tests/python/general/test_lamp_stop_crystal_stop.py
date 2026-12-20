from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import crystal_stop as lib
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class CrystalStop(TestCase):
    def test_snapshot(self):
        for word in ("10110", "11100011110", "10"):
            _, pair = lib.sample(Row(word*50), [(0, 0, 98), (48, 48, 2)], "python")
            self.assertEqual(lib.test(pair[0]), pair[0][:2] != pair[1])
        with self.assertRaises(ValueError):
            lib.board(-1)
        with self.assertRaises(ValueError):
            lib.test("1"*97)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_alarm(self):
        idle = lib.board()
        self.assertEqual((idle.start, len(idle.left), len(idle.right)), (-752, 656, 20))
        self.assertFalse(lib.observe(idle, 9000).reports)
        for i in (*range(8), 14, 41):
            for b in range(2):
                with self.subTest(i=i, b=b):
                    row = lib.board(i, b)
                    self.assertEqual((idle.start, idle.left, idle.right),
                                     (row.start, row.left, row.right))
                    s = lib.witness(i, b)
                    v = lib.observe(row, s+100)
                    self.assertTrue(v.reports and v.reports[0] >= 48*i)
                    self.assertTrue(any(s <= t <= s+27 for t in v.reports))
                    if i % 7 == 0:
                        t = 1571 + 984*(i//7)
                        self.assertEqual(v.data[t], str(b))
                        self.assertIn(t+1-b, v.reports)
                    spots = [*v.reports[:5], 0, s-24, s+27]
                    _, samples = lib.sample(row, ((t, lib.SITE, 98) for t in sorted(spots)))
                    for t, bits in zip(sorted(spots), samples):
                        self.assertEqual(lib.test(bits), t in v.reports)


if __name__ == "__main__":
    main()
