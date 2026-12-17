import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_resume.double_relay_bobbin_track_post_resume import align, deadline, first_pair, fixture, replay
from research.general.orbits.orbits import EXE, sample


class ResumeTests(unittest.TestCase):
    def test_ranks(self):
        for n in range(90):
            for low in (0, 70, 80, 999, 1 << 1024):
                i = align(n, low)
                self.assertIn(i-low, range(20, 60))
                self.assertEqual(i % 40, n % 40)
        for p in (0, 1, 3):
            for m in (1, 2, 5, 10):
                i, j = first_pair(p, m)
                self.assertEqual((i % 40, j % 40), (0, 1))
                self.assertGreaterEqual(i, 8*m+20)
                self.assertGreater(j, i+deadline(p, m, i, 0)+1000)

    def test_permit(self):
        for code in ("0001", "1001", "001", "101"):
            p, row = fixture(code, "10010101")
            points = [(s, j, 1) for s, j, _ in p.prior]+[(p.tick+1, 161, 5)]
            _, v = sample(row, points, "python")
            self.assertEqual(v[2]+v[3], "1"+code[0])
            self.assertEqual(v[-1], "01"+code[0]+"0"+code[p.command-3])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_four_routes(self):
        for code in ("0001", "1001", "001", "101"):
            for edit in (None, 163, 165):
                q = replay(code, flip=edit)
                active = (q.launch[2] == "1") ^ (edit == 163)
                high = (q.launch[4] == "1") ^ (edit == 165)
                self.assertEqual(q.arrival, "0110"+str(int(active and high)))
                self.assertEqual(len(q.matches), 2 if active and high else 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            fixture("0", "")
        with self.assertRaises(ValueError):
            replay("101", flip=164)
        with self.assertRaises(ValueError):
            deadline(2, 0, 0, -1)


if __name__ == "__main__":
    unittest.main()
