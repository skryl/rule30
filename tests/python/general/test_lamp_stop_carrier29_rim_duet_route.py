from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import EXE


class DuetRoute(TestCase):
    def test_layout(self):
        entries = ("01", "11", "00", "10", "01", "01")
        plain = route.board("", 0, 0, entries)
        for w in ("", "0", "1", "01"):
            row = route.board(w, 0, 1, entries)
            off = route.board(w, 0, 1, entries, fire=False)
            pin = 22095+290290*len(w)
            self.assertEqual((row[pin], off[pin]), (0, 1))
            self.assertEqual((row.left, row.right), (plain.left, plain.right))
            self.assertEqual((row.start-plain.start) % 3741, 0)
            self.assertEqual((row.start+len(row.data)-plain.start-len(plain.data)) % 35, 0)
        with self.assertRaises(ValueError):
            route.board("0", 1, 0, ("00", "11"))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live_selector(self):
        arms = ("01", "11")
        for a, b, edit in product((0, 1), repeat=3):
            with self.subTest(a=a, b=b, edit=edit):
                r = route.observe("", a, b, arms, edit=bool(edit))
                flag = (1-(a ^ edit)) & b
                self.assertEqual((r.selector, r.command, r.reply), (flag, flag, flag))
                self.assertEqual((r.tick, r.following), (56270+14964*flag, 1-flag))
        self.assertIsNone(route.observe("", 0, 1, arms, fire=False).tick)

    @skipUnless(EXE.is_file() and environ.get("RULE30_ROUTE_WIDE") == "1",
                "set RULE30_ROUTE_WIDE=1 for the long nonzero count")
    def test_nonzero_count(self):
        r = route.observe("1", 0, 1, ("11", "00", "10", "01"))
        self.assertEqual((r.command, r.reply, r.following), (3, 0, 1))
        self.assertEqual(r.tick, 56270+14964*49)


if __name__ == "__main__":
    main()
