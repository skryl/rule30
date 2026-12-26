from os import environ
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_duet_product as product
from research.general.orbits.orbits import EXE
from research.general.branches.branch import INVERSE_EXE


class DuetProduct(TestCase):
    def test_encoding(self):
        self.assertEqual(product.literals("10", "11"), "11100110")
        self.assertEqual(product.literals("10", "11", terminal=True), "111+0011+0")
        with self.assertRaises(ValueError):
            product.literals("0", "00")

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_threshold(self):
        for y in ("10", "11"):
            r = product.test("11", y, 2)
            self.assertEqual(r.counts, (0, y.count("1"), int(y == "10")))

    @skipUnless(EXE.is_file() and environ.get("RULE30_PRODUCT_WIDE") == "1",
                "set RULE30_PRODUCT_WIDE=1 for the large table")
    def test_command(self):
        r = product.read("", "1", "1", ("11", "01"))
        self.assertEqual(r[1:], ("01010", 1283318, 1, 0, 1))


if __name__ == "__main__":
    main()
