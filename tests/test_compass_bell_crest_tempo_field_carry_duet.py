import itertools
import unittest

from research.tempo.field_carry_duet import compass_bell_crest_tempo_field_carry_duet as duet
from research.general.orbits.orbits import EXE
from research.general.sparse_tag.sparse_tag import source, write
from research.watch_head.fork.watch_head_fork import PRELOAD


class DuetTests(unittest.TestCase):
    def test_digits(self):
        self.assertEqual(tuple(duet.digits("")), ())
        self.assertEqual(tuple(duet.digits("0001")), ((0, 0), (1, 0)))
        self.assertEqual(tuple(duet.digits("0000")), ((1, 1), (0, 0)))
        for n in range(10):
            for w in itertools.product("01", repeat=n):
                word = "".join(w)
                mismatch = any(x != y for x, y in duet.digits(word))
                self.assertEqual(mismatch, source(word).mark is not None)
        for m in range(10):
            for n in range(10):
                word = write("U"*m+"D"+"U"*n+"E")
                self.assertEqual(any(x != y for x, y in duet.digits(word)), m != n)

    def test_arbitrary_phase(self):
        p = duet.PERIOD
        t = 4*p+795
        column = ["0"]*(t+1)
        column[2] = column[p+2] = column[t] = "1"
        self.assertEqual(duet.scan("".join(column)), (t,))
        column[2*p+2] = "1"
        self.assertEqual(duet.scan("".join(column)), ())

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_contacts(self):
        p = duet.PERIOD
        run = duet.replay("0001")
        self.assertEqual(run.alarms, (11*p+9228,))
        self.assertEqual(run.onsets, (12*p+9228,))
        self.assertEqual(run.sparse_mark, 3)
        for e, f in ((1, 0), (0, 1)):
            changed = duet.replay("0001", edit=(1, e, f))
            self.assertEqual(changed.alarms, ())
            self.assertEqual(run.selectors[:12], changed.selectors[:12])
            self.assertNotEqual(run.selectors[12], changed.selectors[12])
