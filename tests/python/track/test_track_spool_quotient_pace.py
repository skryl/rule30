"""Check the fine timing bank and the quotient on entire mixed-word orbits."""

import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.track.spool import quotient_pace as q


class QuotientPace(unittest.TestCase):
    def test_dense_geometry(self):
        for n in range(10):
            dimensions = set()
            for row in itertools.product("01", repeat=n):
                word = "".join(row)
                v = q.dense(word)
                d = int(word[::-1] or "0", 2)
                self.assertEqual(q.delay(v), d)
                self.assertEqual(q.arrival(v), 68*q.age(v)+34*d)
                self.assertEqual(q.contact(v), 146+68*(q.age(v)+d//2))
                self.assertLess(q.padding(v), 68)
                dimensions.add((q.age(v), q.width(v), q.padding(v)))
            self.assertEqual(len(dimensions), 1)

    def test_layout(self):
        for word in ("", "0", "1101", "001011"):
            v = q.dense(word)
            raw, end = q.signal(v), 1194+q.width(v)+2521
            for n, w in q.chunks(v):
                end -= n
                self.assertEqual((raw >> end) & ((1 << n)-1), w)
            self.assertEqual(end, 0)
            self.assertEqual(q.board(v), (raw << 164) | q.SEED)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full-orbit replay")
    def test_all_four_bit_inputs(self):
        for row in itertools.product("01", repeat=4):
            word = "".join(row)
            v = q.dense(word)
            _, samples = q.replay(v)
            marks = "".join((str(int(b == "0"))+b+str(int(b == "0"))) for b in word)
            self.assertEqual("".join(samples[:-3]), marks)
            self.assertEqual(int(samples[-3][::-1], 2), q.CODE["high"][1])
            self.assertEqual(int(samples[-2][::-1], 2), 0x2690+256*int(word[0]))
            self.assertEqual(samples[-1], word[0])
            self.assertEqual((q.contact(v)-146)//68-q.age(v), int(word[:0:-1], 2))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full-orbit replay")
    def test_single_mark_edit(self):
        before, after = q.dense("1010"), q.dense("1110")
        t, x, _ = q.probes(before)[5]
        _, changed = sample(q.initial(before), q.probes(after), flip=(t, x))
        _, reference = q.replay(after)
        self.assertEqual(changed[6:], reference[6:])
        self.assertEqual(q.contact(after)-q.contact(before), 68)


if __name__ == "__main__":
    unittest.main()
