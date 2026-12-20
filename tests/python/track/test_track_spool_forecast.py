import unittest

from research.track.spool.forecast import Binary, PIN, State, compare, encode, selected, tape


class Forecast(unittest.TestCase):
    def test_equal_geometry(self):
        left, right = map(compare, (1, 61))
        for c in (left, right):
            self.assertEqual(c.bits, 17592186723893248)
            self.assertEqual(c.letters, 524288020)
            self.assertEqual(c.site, 43572845871105)
            self.assertEqual(c.pulses_from, 1519965597201361077)
        self.assertEqual((left.label, left.first, left.bit), (35, 33153, 0))
        self.assertEqual((right.label, right.first, right.bit), (173, PIN, 1))

    def test_after_prior_operation(self):
        for pc in (1, 61):
            first, replay = compare(pc), compare(pc, previous=True)
            self.assertGreater(replay.bits, first.bits)
            self.assertEqual(replay.pulses_from, 49398863087523698805)
            self.assertEqual((replay.site, replay.first, replay.bit),
                             (first.site, first.first, first.bit))

    def test_before_during_and_after(self):
        layout = Binary()
        word = encode(layout, State(61, 1, 0))
        path = []
        for _ in range(3):
            path.append(selected(layout, word)[2])
            word = tape.advance(layout, word).word
        self.assertEqual(path, [0, 1, 0])
        self.assertEqual(word.blocks, 0)
        self.assertEqual(selected(layout, word)[2], 0)

    def test_bounds(self):
        layout = Binary()
        self.assertEqual(selected(layout, tape.Word(0)), (0, None, 0))
        self.assertEqual(selected(layout, tape.Word(5), 1), (1, None, 0))
        self.assertEqual(selected(layout, tape.Word(5), 0), (1, 17, 0))
        with self.assertRaises(ValueError):
            selected(layout, tape.Word(5), -1)
        with self.assertRaises(ValueError):
            compare(173)


if __name__ == "__main__":
    unittest.main()
