import unittest

from research.quick_stop.queue.quick_stop_queue import CHANGES, DATES, STRIP, commands, encode, replay
from research.quick_stop.free.quick_stop_free import EARLY, raw


class QueueClock(unittest.TestCase):
    def test_common_plate(self):
        for word in DATES:
            x = encode(word)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (-4, 95, 143, "0"))
            self.assertEqual(sum(x[i+1] << i for i in range(53)), STRIP)
            if word:
                self.assertEqual(x[86], int(word[0]))
            if len(word) == 2:
                self.assertEqual(x[78 if word[0] == "1" else 75], int(word[1]))

    def test_visits(self):
        history = [(u.phase, u.tape, u.tick, u.site) for u in commands("10")]
        self.assertEqual(history, [(0, "10", 0, 86), (1, "01", 770, 848),
                                   (2, "1", 818, 890), (0, "", 946, None)])
        single = commands("1")
        self.assertEqual([u.tape for u in single], ["1", "1"])
        self.assertEqual([u.marked for u in single], [False, True])

    def test_all(self):
        for word, date in DATES.items():
            self.assertEqual(replay(word, backend="python").stop, date)

    def test_interventions(self):
        for word, choices in CHANGES.items():
            for edit in choices:
                self.assertEqual(replay(word, edit=edit).stop, 901 if edit == "late" else None)
        for u, v, i in (("1", "0", 86), ("11", "10", 78)):
            x, y = encode(u), encode(v)
            self.assertEqual([j for j in range(-4, 91) if x[j] != y[j]], [i])

    def test_oscillator(self):
        for word, date in DATES.items():
            beat = "".join(v[3] for v in raw(encode(word), 110)[1])
            self.assertEqual(beat[:date], (EARLY*110)[:date])
            if date is not None:
                self.assertEqual(beat[date-4:date+1], "11101")
                self.assertEqual(beat[date-11], "0")

    def test_bad_input(self):
        for word in ("001", "2"):
            with self.assertRaises(ValueError):
                replay(word)
        with self.assertRaises(ValueError):
            replay("01", edit="child")
        with self.assertRaises(ValueError):
            replay("1", cycles=2)


if __name__ == "__main__":
    unittest.main()
