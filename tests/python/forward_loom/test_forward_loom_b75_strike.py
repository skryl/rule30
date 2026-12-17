import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.b75_strike.forward_loom_b75_strike import MARK, UNIT, replay, tape
from research.general.orbits.orbits import EXE


class Strike(unittest.TestCase):
    def test_domain(self):
        for bad in ("", "1x"):
            with self.assertRaises(ValueError):
                replay(bad)
        with self.assertRaises(ValueError):
            replay("01", short=True)
        with self.assertRaises(ValueError):
            replay("1", start=7)
        with self.assertRaises(ValueError):
            tape(-1)

    def test_reference(self):
        self.assertEqual(replay("1", start=1, short=True, backend="python")[1], (MARK,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_contacts(self):
        for m in range(7):
            for event in ("0", "1"):
                _, found = replay(event, start=m, right="1101", short=True, scan=True)
                expected = (MARK,) if event == "1" and m in (0, 1, 2, 4) else ()
                self.assertEqual(found, expected)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_reset(self):
        self.assertEqual(len(tape(1)), UNIT)
        for event in ("0", "1"):
            _, found = replay(event, start=3, right="101")
            self.assertEqual(found, ())


if __name__ == "__main__":
    unittest.main()
