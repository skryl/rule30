import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words
from research.queue_dial.pin.queue_dial_pin import distance, observe, replay, scale, seed


class PinTest(unittest.TestCase):
    def test_taps_on_unshifted_single(self):
        for j in range(11):
            t = 1 << j
            _, (row,) = sample(Row("1"), [(t, -t, 2*t+1)])
            self.assertEqual(distance(j), row[::-1].index("1", 1))

    def test_width_including_padding(self):
        for word in words(3):
            row = seed(word)
            self.assertEqual(scale(row), 8**len(word))
            self.assertEqual(scale(Row("000"+row.data+"00", row.start-3)), scale(row))

    def test_every_initial_report(self):
        for word in words(3):
            log = replay(Program(("",)), word, len(word)+2)
            self.assertEqual(log[0].sites, (1, 0))
            self.assertEqual(log[0].tick, 4)
            self.assertEqual([v.head for v in log], [*word, None])
            self.assertEqual(log[-1].raw, "01")

    def test_appends_and_phase(self):
        p = Program(("01", "", ""))
        log = replay(p, "1", 5)
        self.assertEqual([v.tick for v in log], [4, 442, 634, 2042])
        self.assertEqual([v.head for v in log], ["1", "0", "1", None])
        self.assertEqual(log, observe(seed("1"), p, 5, "python"))

    def test_same_taps_different_words(self):
        p = Program(("",))
        a, b = [replay(p, word, 1)[0] for word in ("00010", "10000")]
        self.assertEqual(a.sites, b.sites)
        self.assertEqual(a.rear, b.rear)
        self.assertEqual((a.head, b.head), ("0", "1"))

    def test_off_schedule(self):
        # This endless queue exhibits the first alarm pattern at tick 6.
        row = seed("1")
        self.assertEqual(sample(row, [(6, 3, 1), (6, 2, 1)])[1], ["0", "1"])
        self.assertEqual([v.head for v in replay(Program(("1",)), "1", 4)], ["1"]*4)

    def test_zero_visits(self):
        self.assertEqual(replay(Program(("",)), "", 0), [])

    def test_errors(self):
        for row in (Row(""), Row("11", -1), Row("1", 1), Row("1", left="01")):
            with self.assertRaises(ValueError):
                scale(row)
        with self.assertRaises(ValueError):
            distance(-1)
        with self.assertRaises(ValueError):
            observe(seed(""), Program(("",)), -1)
