import unittest

from research.compass_queue.flare_retry_tags import compass_queue_flare_retry_tags as reader


class Tags(unittest.TestCase):
    def test_moving(self):
        for w, t in zip(reader.WORDS, (None, 790, 0, 0), strict=True):
            self.assertEqual(reader.trace(7, w, backend="python").first, t)

    def test_interventions(self):
        for w, edit in reader.EDITS:
            hit = reader.trace(4, w, edit=edit).first
            self.assertEqual(hit, 790 if w == "11" else None)

    def test_stationary_after_first_edit(self):
        x = reader.encode(3, "10")
        _, rows = reader.sample(x, [(t, -2, 4) for t in range(790)], "python",
                                flip=(0, x.start+32))
        self.assertEqual(rows.index("0011"), 711+26*3)

    def test_decode(self):
        self.assertIsNone(reader.recover(0))
        for x, w in reader.SEEDS.items():
            y = x
            for _ in range(512):
                self.assertEqual(reader.recover(y), w)
                y = reader.advance(y)
            self.assertEqual(y, x)

    def test_tags(self):
        self.assertEqual(reader.tags(0xAF << 14), (True, False))
        self.assertEqual(reader.tags(0x1420), (False, True))
        self.assertEqual(reader.tags(0), (False, False))

    def test_reject_bad_edit(self):
        with self.assertRaises(ValueError):
            reader.trace(0, "00", edit="middle")
