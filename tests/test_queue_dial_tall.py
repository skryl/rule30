import unittest

from research.queue_dial.tall.queue_dial_tall import GUARD, IGNORE, MASKS, PINS, WORDS, launch, replay, result, start, votes


class DialTallTest(unittest.TestCase):
    def test_dates(self):
        self.assertEqual(sorted(start(m) for m in MASKS),
                         [0, 224, 1792, 2016, 14336, 14560, 16128, 16352])
        self.assertEqual([launch(m) for m in MASKS],
                         [54939472, 54996816, 53104464, 53161808,
                          40259408, 40316752, 38424400, 38481744])

    def test_independent(self):
        self.assertEqual(len(GUARD), 8)
        for m, z in zip(MASKS, WORDS, strict=True):
            self.assertEqual(votes(z), m)
            for w in MASKS:
                y = z
                for i, a, b in zip(PINS, m, w, strict=True):
                    if a != b:
                        y ^= 1 << i
                self.assertEqual(GUARD[y & ~IGNORE], m)
                self.assertEqual(votes(y), w)
                self.assertEqual(result(y), w.count("1") >= 2)

    def test_native(self):
        replay()
        self.assertEqual(replay("python", 50), "python")
