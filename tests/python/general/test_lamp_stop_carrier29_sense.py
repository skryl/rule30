from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_sense as lib
from research.general.lamp_stop.carrier29_pair import Signal
from research.general.orbits.orbits import EXE


class SenseTest(TestCase):
    def test_exteriors(self):
        banks = [lib.Banks("10", "00"), lib.Banks("1", "0")]
        x, y = [lib.board(bits, banks) for bits in ("01", "00")]
        self.assertEqual((x.start, x.left, len(x.right)), (-1-2*715-2*551-3918*3, "0", 35))
        self.assertEqual(x.data[:-2*715-35], y.data[:-2*715-35])
        with self.assertRaises(ValueError):
            lib.observe("", banks, 2)

    def test_reference(self):
        self.assertEqual(lib.observe("1", [lib.Banks("", "")], backend="python").counts, (1, 0))

    def check(self, bits, banks, index=None):
        actual = lib.observe(bits, banks, index)
        counts, groups, pins = [bits.count("1")], [], ""
        for i, bank in enumerate(banks):
            sign = int(counts[-1] > 0)
            pins += str(sign)
            sign ^= int(i == index)
            counts.append(2*(bank.positive if sign else bank.zero).count("1"))
            visits = [Signal(0, sign)]
            for command in bank.pairs():
                for d in command:
                    h, b = visits[-1]
                    visits.append(Signal(h+int(b == int(d)), 1-b))
            groups.append(tuple(visits))
        self.assertEqual(actual.pins, pins)
        self.assertEqual(actual.counts, tuple(counts))
        self.assertEqual(actual.visits, tuple(groups))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_causal_decision(self):
        for bits, x, y in product(("", "11"), "01", "01"):
            banks = [lib.Banks(x, y), lib.Banks("0", "1")]
            for i in (None, 0, 1):
                with self.subTest(bits=bits, x=x, y=y, edit=i):
                    self.check(bits, banks, i)
        banks = [lib.Banks("000", "110"), lib.Banks("111", "000"),
                 lib.Banks("00", "10")]
        for i in (None, 0, 1, 2):
            self.check("101", banks, i)


if __name__ == "__main__":
    main()
