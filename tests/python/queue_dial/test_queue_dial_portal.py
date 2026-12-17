from itertools import product
import unittest

from research.queue_dial.portal.queue_dial_portal import prepare, replay


class Portal(unittest.TestCase):
    def test_dimensions(self):
        for n in (0, 2, 4, 6, 8):
            assignments = [prepare("".join(bits)) for bits in product("01", repeat=n)]
            self.assertEqual(len({(len(raw), h, k) for raw, h, k in assignments}), 1)
            self.assertEqual(len({raw for raw, _, _ in assignments}), 1 << n)

    def test_guard(self):
        for w in ("00", "01", "10", "11"):
            _, k, b, event, other, out = replay(w)
            self.assertGreater(k, 8*len(prepare(w)[0]))
            self.assertEqual((event, other), (43, None) if b else (None, 43))
            self.assertEqual(out, "0000000" if b else "0010111011101110111011")

    def test_short(self):
        for w in ("", "0011", "1110"):
            _, _, b, event, other, out = replay(w, "1", "01")
            self.assertEqual(b, w.count("1") % 2)
            self.assertEqual((event, other, out), (43, None, "0") if b else (None, 43, "01"))
