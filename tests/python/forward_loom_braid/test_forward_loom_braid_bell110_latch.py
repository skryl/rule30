import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_bobbin.forward_loom_braid_bell110_bobbin import field
from research.forward_loom_braid.bell110_latch.forward_loom_braid_bell110_latch import (
    EDITS, RING, SLEEP, check_data, classify, data, replay, tape,
)
from research.general.orbits.orbits import EXE


class Codes(unittest.TestCase):
    def test_lookup(self):
        self.assertEqual(RING & SLEEP, 0)
        self.assertEqual(classify("011001"), "listen")
        self.assertEqual(classify("001100"), "ring")
        self.assertEqual(classify("101101"), "sleep")
        self.assertEqual([j for j in range(63) if data(0)[j] != data(1)[j]], [54])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            tape(0)
        with self.assertRaises(ValueError):
            classify("0110")
        with self.assertRaises(ValueError):
            replay(data(0), edit=0)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Latch(unittest.TestCase):
    def test_permanent(self):
        check_data()
        self.assertTrue(tape(3).endswith(tape(2)))
        self.assertTrue(tape(2).endswith(tape(1)))
        quiet = replay(data(0))
        self.assertEqual(quiet.gates, (176, 0, 128))
        self.assertEqual(quiet.windows, ("010101", "101101", "101010"))
        self.assertIsNone(quiet.first)
        self.assertEqual(quiet.starts_checked, 31562)

    def test_retry(self):
        hit = replay(data(1))
        self.assertEqual((hit.first_flag, hit.second_flag), ("0110", "0110"))
        self.assertEqual(hit.windows, ("011001", "001100"))
        self.assertEqual(hit.gates, (176, 48))
        self.assertEqual(hit.first, 21481)
        self.assertEqual(hit.starts_checked, 21482)

    def test_generated_edits(self):
        for i in range(len(EDITS)):
            with self.subTest(edit=i):
                r = replay(data(1), edit=i)
                self.assertIsNone(r.first)
                self.assertIn("sleep", r.actions)
                self.assertEqual(r.actions.index("sleep"), (2, 0, 0, 1, 1, 2, 1, 2)[i])
                if i >= 4:
                    self.assertEqual(r.windows[0], "011001")
                    self.assertEqual(r.windows[1], "101101" if i in (4, 6) else "010101")
                else:
                    self.assertNotEqual(r.windows[0][:4], "0110")

    def test_bobbin(self):
        for w in ("", "0010"):
            with self.subTest(w=w):
                r = replay(field(w), 2)
                self.assertEqual(r.windows, ("101101", "101010"))
                self.assertEqual(r.actions, ("sleep", "asleep"))
                self.assertIsNone(r.first)


if __name__ == "__main__":
    unittest.main()
