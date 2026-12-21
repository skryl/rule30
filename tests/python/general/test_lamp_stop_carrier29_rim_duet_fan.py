from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_fan as fan
from research.general.orbits.orbits import EXE


class DuetFan(TestCase):
    def test_fixed_exteriors(self):
        entries = ("01", "00", "11")
        a = fan.plain("")
        for w in ("", "0", "1", "01", "11"):
            x = fan.board(w, entries)
            self.assertEqual((x.left, x.right), (a.left, a.right))
            self.assertEqual(x.start % 3741, 3740)
            self.assertEqual((x.start+len(x.data)) % 35, 34)
        self.assertEqual((len(a.left), len(a.right)), (3741, 35))
        with self.assertRaises(ValueError):
            fan.board("11", ("00", "10"))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_addressed_handoff(self):
        for a, b, edit in product((0, 1), repeat=3):
            with self.subTest(a=a, b=b, edit=edit):
                r = fan.observe("", [f"{a}{b}"], edit=bool(edit))
                self.assertEqual((r.tick, r.reply), (1025, a))
                self.assertEqual(r.following, (1-(a ^ edit)) & b)
                self.assertEqual(r.lags[1], (a ^ edit)+91+b)
        self.assertIsNone(fan.observe("", ("01",), fire=False).tick)

    @skipUnless(EXE.is_file() and environ.get("RULE30_FAN_WIDE") == "1",
                "set RULE30_FAN_WIDE=1 for the long address checks")
    def test_variable_choice(self):
        for bit in (0, 1):
            with self.subTest(bit=bit):
                r = fan.observe(str(bit), ("01", "11"))
                self.assertEqual((r.tick, r.reply, r.following),
                                 (1025+3741*(92+4*bit), bit, 1-bit))
                self.assertEqual(fan.observe(str(bit)).tick, 1025+3741*(93+bit))


if __name__ == "__main__":
    main()
