from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_bus as bus
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import EXE


class DuetBus(TestCase):
    def test_encoding(self):
        for n in range(1, 7):
            for data in product("01", repeat=n):
                word = "".join(data)
                rec = bus.record(word)
                self.assertEqual(len(rec), 2*n)
                self.assertEqual(rec.count("1"), n)
                self.assertEqual(rec[0]+rec[1::2][:-1], word)
                self.assertNotEqual(rec[0], rec[-1])
        for wrong in ("", "1a"):
            with self.assertRaises(ValueError):
                bus.record(wrong)
        with self.assertRaises(ValueError):
            bus.board("", 1, 1, ("0", "10"))
        with self.assertRaises(ValueError):
            bus.board("0", 1, 1, ("00", "10"))

    def test_fixed_phases(self):
        # The size class 2+203k aligns both exteriors with the old Route.
        for k in (0, 1, 2, 31, 10**6):
            _, pads, boot, shift = bus.sizes(2+203*k)
            self.assertEqual(pads, 3)
            self.assertEqual((boot-route.BOOT) % 3741, 0)
            self.assertEqual((shift-route.SHIFT) % 35, 0)
        for a, b in product((0, 1), repeat=2):
            self.assertEqual(bus.selector(2, a, b), route.selector(a, b))
        base = bus.board("", 1, 0, ("01", "11"))
        for bits in ("", "1", "00"):
            row = bus.board(bits, 0, 1, ("01", "11")*(len(bits)+1))
            self.assertEqual((row.left, row.right), (base.left, base.right))
            self.assertEqual((row.start-base.start) % 3741, 0)
            self.assertEqual((row.start+len(row.data)-base.start-len(base.data)) % 35, 0)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_two_arms(self):
        words = ("001", "110")
        for a, b, edit in product((0, 1), repeat=3):
            with self.subTest(a=a, b=b, edit=edit):
                result = bus.observe("", a, b, words, edit=bool(edit))
                chosen = (1-a) & b
                self.assertEqual(result.index, chosen)
                self.assertEqual(result.header, chosen)
                self.assertEqual(result.tick, 81094+22446*chosen)
                self.assertEqual(result.operands, words[chosen][1:])
                for panel, bit in zip(result.tables, result.operands):
                    h = chosen ^ edit
                    self.assertEqual(len(panel), 16)
                    self.assertEqual(int(panel[1]), h & int(bit))
                    self.assertEqual(int(panel[6]), h ^ int(bit))
                    self.assertEqual(int(panel[7]), h | int(bit))

    @skipUnless(EXE.is_file() and environ.get("RULE30_BUS_WIDE") == "1",
                "set RULE30_BUS_WIDE=1 for the long nonzero count")
    def test_late_arm(self):
        base = bus.board("", 0, 1, ("01", "11"))
        wide = bus.board("", 0, 1, ("01"+"0"*203, "11"+"0"*203))
        self.assertEqual((wide.left, wide.right), (base.left, base.right))
        self.assertEqual((wide.start-base.start) % 3741, 0)
        self.assertEqual((wide.start+len(wide.data)-base.start-len(base.data)) % 35, 0)
        result = bus.observe("1", 0, 1, ("000", "100", "111", "001"))
        self.assertEqual((result.index, result.header, result.operands), (3, 0, "01"))
        self.assertEqual(result.tick, 81094+22446*49)


if __name__ == "__main__":
    main()
