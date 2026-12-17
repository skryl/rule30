import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_retry.forward_loom_braid_bell110_retry import replay, retry_row
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Retry(unittest.TestCase):
    def test_second_packet(self):
        r = replay()
        self.assertEqual(r.arrivals, ("11001", "11001"))
        self.assertEqual((r.triples, r.gates), (("100", "101"), (176, 48)))
        self.assertEqual(r.first, 21479)

    def test_causal_change(self):
        r = replay(cancel=True)
        self.assertEqual((r.arrivals, r.gates), (("11001", "11001"), (176, 176)))
        self.assertEqual((r.first, r.starts_checked), (None, 21480))

    def test_control(self):
        x, y = retry_row(), retry_row(True)
        self.assertEqual(x.start, y.start)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b], [-5])
        r = replay(idle=True)
        self.assertEqual((r.gates, r.first), ((24, 24), None))


if __name__ == "__main__":
    unittest.main()
