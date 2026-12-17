"""One-row Flare observations across missed reports and live edits."""
from itertools import product
import random
import unittest

from research.double_relay_bobbin_track.flare_echo.double_relay_bobbin_track_flare_echo import (
    LEGAL, alarm, bell, bobbin, certify, intercept, reel, replay,
)
from research.flare.first.flare_first import bit, packed
from research.general.rule30.rule30 import Row


class Echo(unittest.TestCase):
    def test_simultaneous_readout(self):
        self.assertEqual(certify(), (110, 35, 52, 23, 112, 24, 45, 36, 62, 3, 68))
        for value in range(128):
            self.assertEqual(alarm(packed(value, 7)), value not in LEGAL)
        with self.assertRaises(ValueError):
            alarm("0011")

    def test_varied_east_on_exact_cones(self):
        # Arbitrary data above the four armed bits, with several station offsets.
        rng = random.Random(262639)
        left = "".join(str(bit(46-i)) for i in range(143))
        dates = set()
        for n in range(3):
            for _ in range(4):
                field = "0001"+"".join(rng.choices("01", k=45))
                x = Row(field, 9+13*n, left, "11101001")
                r = replay(x, 210, backend="python")
                scalar = tuple(t for t, cells in enumerate(x.cone(-5, 1, 210))
                               if alarm("".join(map(str, cells))))
                self.assertEqual(scalar, r.reports)
                dates.add(r.first)
        self.assertGreaterEqual(len(dates), 3)

    def test_intercept_before_and_after_turn(self):
        for m in (1, 3):
            self.assertIsNone(intercept(m, False).first)
            a = intercept(m, True)
            self.assertEqual(a.first, 572*(4*m+1)+40)
            self.assertEqual(a.checked, 11)
            for j in range(2*m+1, 4*m+2):
                self.assertIsNone(intercept(m, True, edit=j).first)
        with self.assertRaises(ValueError):
            intercept(2, True, edit=4)

    def test_reel(self):
        from research.compass_queue.flare_reel_full.compass_queue_flare_reel_full import due
        for n in range(3):
            for w in map("".join, product("01", repeat=n)):
                active = n % 2 or "1" not in w[1::2]
                self.assertEqual(reel(w).first, due(n)+1 if active else None)

    def test_bobbin_generated_and_terminal(self):
        for n in (0, 2):
            self.assertIsNone(bobbin(n, active=False).first)
            for edit, date in ((None, 1349), (129, 1536), (265, 1415)):
                r = bobbin(n, edit=edit)
                self.assertEqual(r.first, date+26*n)
                self.assertGreaterEqual(r.checked, 11)

    def test_direct_and_modified_bell(self):
        from research.quick_library.steer_switch_bell.quick_library_steer_switch_bell import period, place
        t = period(2)
        for word in ("00", "01", "10", "11"):
            expected = t + 2*place(t)-2 if "1" in word else None
            for edited in (False, True):
                self.assertEqual(bell(word, diagnostic=edited).first, expected)


if __name__ == "__main__":
    unittest.main()
