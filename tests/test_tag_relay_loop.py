"""Both freshly appended heads drive a one-site physical choice."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay.loop.tag_relay_loop import APPENDANTS, LOOP, MARK, PERIOD, cut, replay, source


class Program(unittest.TestCase):
    def test_timing(self):
        self.assertEqual(source(700), LOOP*100+("1",))
        for n in (0, 1, 3, 12, 40):
            for b in (0, 1):
                v = cut(n, b)
                self.assertEqual(APPENDANTS[(v-1) % 7], str(b)+"1")
                self.assertEqual(APPENDANTS[v % 7], "1")
                deadline = 7*n+(3 if b else 10)
                tapes = source(deadline+3, edit=(n, b))
                self.assertEqual(tapes.index(""), deadline)
                self.assertEqual(tapes[deadline:], ("",)*4)
                self.assertEqual(tapes[v], str(1-b)+"1")
                self.assertEqual(tapes[v+1], "1"*(2-b))

    def test_errors(self):
        with self.assertRaises(ValueError):
            source(0)
        for edit in ((0, 2), (-1, 0), (1, 1)):
            with self.assertRaises(ValueError):
                source(5, edit=edit)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_one_cell(self):
        def read(edit=None):
            return replay(5, edit=edit, right="11001")
        normal, skip, send = read(), read((0, 1)), read((0, 0))
        self.assertEqual(normal.tapes, LOOP[:6])
        self.assertEqual(skip.tapes, ("1", "01", "1", "", "", ""))
        self.assertEqual(send.tapes, ("1", "11", "11", "1", "11", "11"))
        self.assertEqual(skip.alarms, (209576, 279113))
        self.assertEqual(normal.alarms, ())
        self.assertEqual(send.sensor, normal.sensor)
        self.assertEqual([t for t, (a, b) in enumerate(zip(skip.sensor, normal.sensor)) if a != b],
                         [3*PERIOD+MARK, 4*PERIOD+MARK])


if __name__ == "__main__":
    unittest.main()
