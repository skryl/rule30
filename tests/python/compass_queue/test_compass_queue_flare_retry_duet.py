import unittest

from research.compass_queue.flare_retry_duet import compass_queue_flare_retry_duet as duet
from research.general.orbits.orbits import sample


class Duet(unittest.TestCase):
    def test_input(self):
        for word in duet.WORDS:
            x = duet.encode(word)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (0, 79, 137, "0"))
            self.assertEqual(x[74], int(word[0]))
            self.assertEqual(x[66 if x[74] else 63], int(word[1]))
            self.assertEqual(x[78], 1)
        for x, y, j in (("11", "01", 74), ("01", "00", 63), ("10", "11", 66)):
            a, b = duet.encode(x), duet.encode(y)
            self.assertEqual([i for i in range(-1, 80) if a[i] != b[i]], [j])

    def test_active_sites(self):
        self.assertEqual(duet.contacts("00"), {})
        self.assertEqual(duet.contacts("01"), {"writer": (6, 69), "child": (790, 846)})
        self.assertEqual(duet.contacts("10"), {"first": (0, 74)})
        self.assertEqual(duet.contacts("11"), {"first": (0, 74), "writer": (2, 68),
                                                "child": (786, 846)})
        for w, expected in (("01", ["1", "0"]), ("11", ["1", "0", "0"])):
            taps = [(t, j, 1) for t, j in duet.contacts(w).values()]
            self.assertEqual(sample(duet.encode(w), taps, "python")[1], expected)

    def test_ordinary(self):
        for w, expected in (("00", ()), ("01", (2936,)), ("10", (221,)), ("11", duet.TIMES)):
            r = duet.replay(w, backend="python")
            self.assertEqual(r.hits, expected)
            self.assertEqual(r.sparse, () if w == "00" else (790,) if w == "01" else (0,))

    def test_first_edits(self):
        for word, expected in (("10", ()), ("11", (2936,))):
            self.assertEqual(duet.replay(word, edit="first").hits, expected)

    def test_later_edits(self):
        for word, expected in (("01", ()), ("11", (221,))):
            for event in ("writer", "child"):
                r = duet.replay(word, edit=event)
                self.assertEqual(r.hits, expected)
                self.assertEqual(r.sparse, () if word == "01" else (0,))

    def test_absent_from_plate(self):
        plate = duet.LEFT[::-1]
        self.assertNotIn(duet.ALARM, plate+plate)

    def test_bad_inputs(self):
        for w in ("", "0", "100", "a0"):
            with self.assertRaises(ValueError):
                duet.encode(w)
        for w, edit in (("00", "first"), ("10", "child"), ("11", "bad")):
            with self.assertRaises(ValueError):
                duet.replay(w, edit=edit)
