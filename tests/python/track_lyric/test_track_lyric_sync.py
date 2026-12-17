import unittest

from research.general.rule30.rule30 import Program
from research.track_lyric.sync.track_lyric_sync import Book, Result, alert, distance, initial, measure, replay, windows


class Uniform(unittest.TestCase):
    def test_mark(self):
        for n in range(1, 100):
            for k in (1, 2, 10, 127):
                lead = 1 << (3*(n+k)+5)
                high = lead + (1 << (3*n+5)) + 1
                low = lead + (1 << (3*n+4)) + 1
                self.assertEqual(distance(high), 3*k)
                self.assertTrue(alert(high))
                self.assertEqual(distance(low), 3*k+1)
                self.assertFalse(alert(low))
        for top in (0, 1, 16):
            with self.assertRaises(ValueError):
                alert(top)

    def test_same_counts(self):
        zero = Book.make(Program(("0",)))
        one = Book.make(Program(("1",)))
        self.assertEqual(initial(zero, 1), (6144, 28736))
        self.assertEqual(initial(one, 1), (6144, 29760))
        self.assertEqual(measure(zero, 17889), Result(17889, 47, 230912))
        self.assertEqual(measure(one, 18401), Result(18401, 63, 254464))
        self.assertEqual(measure(zero, 133345), Result(133345, 71, None))
        self.assertEqual(measure(one, 145633), Result(145633, 455, 2035712))

    def test_raw(self):
        program = Program(("0",))
        _, count, answers = replay(program, "1", 34880, "python")
        self.assertEqual(count, 1)
        self.assertEqual(answers, [(34880, 24576, Result(17889, 47, 230912))])
        self.assertEqual(list(windows(Book.make(program), ["00"]*28735, 28736)), [])

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "0", 100)
        with self.assertRaises(ValueError):
            list(windows(Book.make(Program(("1",))), [], 2))
