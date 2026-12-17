import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import SHORT
from research.tag_relay_apex.bridge_echo.tag_relay_apex_bridge_echo import compare, predict, replay


class BridgeEchoTests(unittest.TestCase):
    def test_final_and_merged(self):
        self.assertEqual(predict(5, 0, ()), (((5, 0),), (2115,), (2115,)))
        self.assertEqual(predict(5, 5, (SHORT["odd"],))[2], ())
        with self.assertRaises(ValueError):
            replay(1, 16, ())
        with self.assertRaises(ValueError):
            replay(1, 2, ((5,)*15,))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_ticks(self):
        result = replay()
        self.assertEqual(result.phases, ((1, 0), (5, 1)))
        self.assertEqual(result.differences, (543793,))
        self.assertGreater(result.ticks, 543793)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_variable_commands(self):
        scripts = (SHORT["plain"], SHORT["even"], SHORT["drop"], SHORT["key"])
        r = compare(5, 3, scripts)
        self.assertEqual(r.visits[0], 2115)
        self.assertEqual(r.differences[0], 2115)
        self.assertEqual(len(r.phases), 5)
        self.assertGreater(len(set(b-a for a, b in zip(r.visits, r.visits[1:]))), 1)
