import unittest

from research.compass_queue.flare_reel_twin.compass_queue_flare_reel_twin import OPENING, TIMES, decode, install, replay


class ReelTwinTests(unittest.TestCase):
    def test_all_four(self):
        seen = set()
        for w in ("00", "01", "10", "11"):
            r = replay(w, 61)
            s = replay(w, 61, backend="python")
            self.assertEqual(r.contacts, s.contacts)
            self.assertEqual(r.clock, s.clock)
            self.assertEqual(r.horizontal, s.horizontal)
            self.assertEqual(tuple(e.tick for e in r.contacts[:8]), TIMES)
            self.assertEqual(r.contacts[4].tape, "0"+w[0]+"0"+w[1])
            self.assertEqual(r.contacts[8].tape, "01"*w.count("1"))
            self.assertEqual(r.vertical, 17 if w == "00" else None)
            seen.update(e.key for e in r.contacts[:8])
        self.assertEqual(seen, set(OPENING))

    def test_literals(self):
        original = install("11")
        for w, pins in (("01", [9, 13, 15]), ("10", [6, 7, 10, 11])):
            row = install(w)
            self.assertEqual([i for i in range(-20, 51) if row[i] != original[i]], pins)
            self.assertEqual((row.left, row.right), (original.left, original.right))

    def test_tail_ignores_site_21(self):
        for tag, tape in ((0x165, "0101"), (0x516, "101"), (0x703, "01"), (0x777, "1")):
            for i in range(8):
                x, y, z = ((tag >> (4*j) & 7) + (i >> j & 1)*8 for j in range(3))
                self.assertEqual(decode(x, y, z), tape)

    def test_long_wait(self):
        for w in ("01", "10", "11"):
            r = replay(w, 512)
            self.assertEqual(len(r.contacts), 1033)
            self.assertEqual(r.contacts[-1].tick, 11281)
            self.assertIsNone(r.vertical)

    def test_invalid(self):
        for w in ("", "1", "12", "010"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            replay("00", -1)
