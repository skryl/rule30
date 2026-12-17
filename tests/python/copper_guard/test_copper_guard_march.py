from unittest import TestCase

from research.copper_guard.march.copper_guard_march import PROGRAM, P, replay, run_suffix, source
from research.copper.twice.copper_twice import age


class TestGuardMarch(TestCase):
    def test_generated(self):
        for n in range(29):
            short = source(n, 0)
            long = source(n, 1)
            self.assertEqual(short.word+"10", long.word)
            self.assertEqual((long.tick, long.links), (short.tick, short.links))
            self.assertEqual((short.tape, long.tape), ("01"*(2*n+1), "11"+"01"*(2*n)))
            k = 6+12*n
            gap = 2 << k
            self.assertEqual(age(k, long.tape)-age(k, short.tape), gap)
            self.assertEqual(age(0, long.word)-age(0, short.word), gap)
            self.assertEqual(len(long.word), k)
            self.assertEqual(short.drained-short.tick, P*(age(k+6*n+2, "")-age(k, short.tape)))
            self.assertGreater(short.links, short.tick)
            self.assertGreaterEqual(short.due, short.drained)
            if n > 0 and n % 7 == 0:
                self.assertEqual(short.due, short.drained)
            self.assertIsNone(long.drained)

    def test_continued(self):
        for n in (0, 1, 7):
            record = source(n, 1)
            for phase, tape in PROGRAM.states(record.tape, 2000):
                self.assertIn("1", tape[(-phase) % 6::6])

    def test_suffix_and_intervention(self):
        ray, initial, final = run_suffix()
        self.assertEqual((ray, initial), (-26, (51523359974, 51523359975)))
        self.assertEqual(final, (51524113182, 51524113183))
        for backend in ("auto", "python"):
            for b in (0, 1):
                for edit in (False, True):
                    _, hits = replay(final[b], edit=edit, backend=backend)
                    self.assertEqual(hits, () if b ^ edit else (330,))

    def test_bounds(self):
        for n, b in ((-1, 0), (0, 2), (1, -1)):
            with self.assertRaises(ValueError):
                source(n, b)
        with self.assertRaises(ValueError):
            run_suffix(2)
        with self.assertRaises(ValueError):
            replay(0)
