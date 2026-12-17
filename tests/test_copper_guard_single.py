from unittest import TestCase, skipUnless

from research.copper_guard.overview.copper_guard import FLAG
from research.copper_guard.single.copper_guard_single import replay, single
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, words


class TestGuardSingle(TestCase):
    def test_fronts(self):
        # The last cone reaches only the five right context bits and,
        # at even distances, one cell to the west of the tap.
        for distance in range(4, 20):
            f = distance//2-2
            for context in words(5):
                for west in ("00", "01", "11"):
                    x = Row(west+"0"*(distance-1)+"1"+context, -distance-1)
                    bits = "".join(str(c) for c, in x.cone(-f, -f, f+5))
                    self.assertEqual(single(bits), (f, west == "00"))

    @skipUnless(EXE.is_file(), "requires orbit_fast")
    def test_native_trials(self):
        for j in range(4):
            _, d, rows = replay(j)
            self.assertEqual(d, (13, 14, 22, 23)[j])
            for word, start, site, bits in rows:
                f = d//2-2
                self.assertEqual(single(bits), (f, word == FLAG))
                if word != FLAG:
                    continue
                windows = [(start+i, site, 1) for i in range(f+6)]
                delta = d-f
                # The runner samples before applying a flip on the same tick.
                for dt in (-start, -11, 0, delta-2, delta-1):
                    _, cells = sample(Row("11"), windows, flip=(start+dt, start-2-d+dt))
                    changed = "".join(cells)
                    self.assertEqual(changed[:delta], bits[:delta])
                    self.assertNotEqual(changed[delta], bits[delta])
                    self.assertEqual(single(changed), (f, False))
