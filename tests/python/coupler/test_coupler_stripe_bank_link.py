"""Every observation in a case belongs to the same unmodified initial row."""
from itertools import product
from unittest import TestCase, skipUnless

from research.coupler.stripe_bank import coupler_stripe_bank_link as link
from research.general.orbits.orbits import EXE, sample


class LinkTest(TestCase):
    def test_origin(self):
        for a, b in ((0, 1), (1, 0), (0, 0)):
            data = link.eastern(a, b, 6)
            before = link.dock.install(a+1, b+1, stride=64)
            _, traced = sample(before, [(15, 25, len(data)+32)], "python")
            self.assertEqual(traced, [data+"0"*32])
            self.assertEqual(data[:2], "10")

    def test_common_west(self):
        # The cut occurs immediately before the first bit of the program.
        for low in ((), (0,), (1,)):
            prefixes = set()
            for a, b in ((1, 2), (2, 1), (1, 1), (3, 1)):
                case, u, z, d = link.arrange(("01",), a, b, low)
                row, t, j, phase, _ = case
                self.assertEqual((t, u, d), (770, 768, 6))
                self.assertEqual((row.left, row.right), (link.bank.WEST, "0"))
                self.assertEqual(row.start, 1-28*t)
                i = 4-z-row.start
                self.assertEqual(row.data[i:i+6], link.pin.layout(("01", "01")))
                prefixes.add((j, phase, row.data[:i]))
            self.assertEqual(len(prefixes), 1)

    def test_all_instructions(self):
        for p, a, b in product(("00", "01", "10", "11"), range(2), range(2)):
            _, case, result, trace = link.replay((p,), a, b, backend="python")
            old, control = map(int, p)
            self.assertEqual(result, old ^ (control & (a <= b)))
            t, j = case[1:3]
            self.assertEqual(trace, [(t-2, j-t+2, f"{result}{control}"),
                                     (t, j-t, f"{result}1")])

    def test_clock(self):
        for a, b in ((1, 0), (0, 1), (1, 1)):
            _, case, result, _ = link.replay(("11",), a, b)
            _, start, moves = link.shield.replay(case, result, 8)
            self.assertEqual(result, int(a > b))
            self.assertEqual(start, case[1]+1639)
            self.assertEqual({old ^ new for old, new in moves}, {result})
            self.assertEqual({old for old, _ in moves}, {0, 1})

    @skipUnless(EXE.is_file(), "make orbit_fast for the third gate")
    def test_two_writes(self):
        observed = set()
        for _, (q, a, b), trail, load, pair, date, signal, old, new in link.chain():
            self.assertEqual((load, date), (2034, 432549))
            self.assertEqual(trail[-1], (386, -268, f"{int(a > b)}1"))
            self.assertEqual(pair, (q, int(a > b)))
            self.assertEqual(signal, pair[0] ^ pair[1])
            self.assertEqual(new, old ^ signal)
            observed.add(pair)
        self.assertEqual(observed, set(product(range(2), repeat=2)))

    def test_invalid(self):
        for args in (((), 0, 0), (("01",), -1, 0), (("01",), 0, 1, (2,)),
                     (("01",), 0, 0, (0, 0)), (("11",), 0, 0, (), 3)):
            with self.assertRaises(ValueError):
                link.arrange(*args)
        with self.assertRaises(OverflowError):
            link.arrange(("01", "11"), 0, 1)
