import unittest

from research.tempo.field_carry_rondo import compass_bell_crest_tempo_field_carry_rondo as rondo
from research.watch_head_canal.overview.watch_head_canal import SAFE, verify_safe


class RondoTests(unittest.TestCase):
    def test_repeated(self):
        for n in (1, 2, 5):
            r = rondo.replay(n, suffix=0x3CA7938F)
            self.assertEqual(r.stations, 13*n)
            self.assertEqual(r.marker, 1063+1677*n)
            self.assertEqual((r.singleton, r.empty), (r.marker+93, r.marker+95))
            self.assertEqual(r.first_loss, 1169+1677*n)
            self.assertIsNone(r.locked)

    def test_controls(self):
        verify_safe()
        for v in rondo.chime.WORDS:
            r = rondo.replay(word=v)
            self.assertEqual(r.singleton is not None, v == "0110")
            self.assertEqual(r.first_loss is not None, v == "0110")
            self.assertEqual(r.locked is None, v == "0110")
        self.assertEqual(rondo.replay(word="1110").locked, 2847)

    def test_live_pins(self):
        for edit in rondo.TESTS:
            r = rondo.replay(edit=edit)
            self.assertIsNone(r.first_loss)
            self.assertIsNotNone(r.locked)
            self.assertEqual(r.singleton is not None, edit == (95, 5))
            self.assertIsNone(r.empty)

    def test_earlier_misses(self):
        self.assertIn(rondo.missed(), SAFE)
        for w in ("", "0", "001"):
            self.assertIsNone(rondo.verify_stream(w, through=800))

    def test_arguments(self):
        with self.assertRaises(ValueError):
            rondo.replay(0)
        with self.assertRaises(ValueError):
            rondo.replay(word="0011", edit=(93, 5))
