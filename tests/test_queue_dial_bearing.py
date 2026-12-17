import unittest

from research.general.orbits.orbits import EXE
from research.queue_dial.bearing.queue_dial_bearing import calendar, initial, replay
from research.general.rule30.rule30 import Program


class Bearing(unittest.TestCase):
    def test_residues(self):
        for tape in ("0", "1"):
            row = initial(Program(("",)), tape)
            for r in (0, 1, 100, 200, 1000000):
                value = calendar(row, 0, tape, r)
                self.assertTrue(r <= value.retry < r+143)
                self.assertEqual((38+value.site+39*value.tick) % 143, 92)
                other = calendar(row, 0, tape, value.retry+1)
                self.assertEqual(other.retry, value.retry+143)

    @unittest.skipUnless(EXE.is_file(), "large native light cones")
    def test_native(self):
        seen = set()
        for tape in ("01", "10"):
            _, visits = replay(Program(("",)), tape)
            self.assertEqual("".join(str(v.head) for v in visits), tape)
            seen.update(v.bias for v in visits)
        self.assertEqual(seen, {0, 1})
        _, visits = replay(Program(("1",)), "1")
        self.assertEqual([v.tick for v in visits], [35873, 286209])
