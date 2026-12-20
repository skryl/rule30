"""A common pulse hides a writable bit and supplies it to a quotient gate."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_wake as wake
from research.general.grid_revisit import grid_revisit_phase_fork_wake_half as half
from research.general.grid_revisit.grid_revisit_phase_fork_wake_half_proof import lean as divide
from research.general.grid_revisit.grid_revisit_phase_fork_wake_proof import lean
from research.general.orbits.orbits import EXE, sample


class Encoding(unittest.TestCase):
    def test_certificates(self):
        base = REPO_ROOT / "Rule30"
        self.assertEqual(lean(), (base / "GridRevisitPhaseForkWakeCheck.lean").read_text())
        self.assertEqual(divide(), (base / "GridRevisitPhaseForkWakeHalfCheck.lean").read_text())

    def test_fixed_tails(self):
        a = wake.install("01", "10")
        b = wake.install("1", "1")
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual((len(a.left), len(a.right)), (173774, 12226))
        self.assertEqual(wake.band(24), wake.band(24+34*31))

    def test_arbitrary_pair(self):
        for n in (0, 1, 2, 268, 269, 270, 271, 539, 540, 2027):
            a = half.encode(n, 0)
            b = half.encode(n, 1)
            self.assertEqual(a[:2], b[:2])
            self.assertEqual(a[2][:-1], b[2][:-1])
            self.assertNotEqual(a[2][-1], b[2][-1])
            for value, (requests, data, operands) in enumerate((a, b)):
                self.assertEqual(len(operands), 269)
                i = requests.index("1")
                c, d = 270*i, int(data[i])
                for bit in operands:
                    c += 1-d
                    d ^= int(bit)
                self.assertEqual((c, d), (n, value))


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class OnOrbit(unittest.TestCase):
    def test_recurring_cell(self):
        for d in (0, 1):
            _, visits = wake.replay("01", "0"+str(d), count=36, flip=3)
            for n, v in enumerate(visits):
                self.assertEqual((v.tick, v.site), (23444+3845*n, 20216-1266*n))
                self.assertEqual(v.common, 0x1E92B8C32)
                self.assertEqual(v.data, d ^ (n > 3))
                self.assertEqual(v.restored, "low" if d ^ (n >= 3) else "high")

    def test_idle(self):
        row = wake.install("000", "101")
        windows = [(t, t-3261-5111*n, 2) for t in range(0, 24001, 71) for n in range(4)]
        _, data = sample(row, windows)
        for (t, i, _), word in zip(windows, data, strict=True):
            n = (t-i-3261)//5111
            self.assertEqual(wake.effective(int(word[::-1], 2)), wake.pair(34+31*n+t))

    def test_all_residues(self):
        for requests, data, stream in (("1", "0", "0001"), ("1", "0", "1000"),
                                       ("01", "11", "0000"), ("01", "10", "1000")):
            k = requests.index("1")
            c, d = 270*k, int(data[k])
            for b in stream:
                c += 1-d
                d ^= int(b)
            _, forced = half.replay(requests, data, stream, flip_digit=True)
            self.assertEqual(forced.mod4_gate, d*(c % 4 == 2))
            for change in (False, True):
                u = d ^ change
                _, v = half.replay(requests, data, stream, flip=change, audit=not change)
                self.assertEqual(v.tick, half.epoch(4)+34*c)
                self.assertEqual(v.departure, half.epoch(4)+229+68*(c//2))
                self.assertEqual((v.head, v.data), (0x1E92B8C32, d))
                self.assertEqual(v.word, half.code(c % 2, u))
                self.assertEqual((v.parity, v.quotient_bit), (c % 2, c//2 % 2))
                self.assertEqual((v.even_gate, v.mod4_gate), (u*(c % 2 == 0), u*(c % 4 == 0)))


if __name__ == "__main__":
    unittest.main()
