import unittest
from itertools import product

from research.canal.ballot_latch.canal_ballot_latch import PATCH, PROGRAM, encode, initial, replay, verify, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT


class BallotLatch(unittest.TestCase):
    def test_seed_and_contact(self):
        verify()
        ambient = Row("", 534, LEFT, RIGHT)
        for bits in ("00", "01", "10", "11"):
            a, v = map(int, bits)
            x = encode(bits)
            self.assertEqual([i for i in range(-100, 900)
                              if i not in (6, 14) and ambient[533+i] != x[533+i]],
                             list(PATCH))
            self.assertEqual((x[539], x[547]), (a, v))
            z = replay(bits, rounds=52, backend="python")
            self.assertEqual(z.flips, ())
            self.assertEqual(z.contact, word(a, v))
            self.assertEqual(z.generated, (a, a*v))
            self.assertEqual([s for _, s in z.commands],
                             [s for _, s in PROGRAM.states(initial(bits), 176)])
            self.assertEqual(z.commands[19][1], "1" if not a else "01" if v else "0")
            self.assertEqual(z.commands[20][1], "" if bits == "10" else "1")
            self.assertEqual(z.alarm, 1893 if bits == "10" else None)

    def test_same_column_before_second_contact(self):
        for a in ("0", "1"):
            records = [replay(a+v, change=change, east=east, backend="python")
                       for v, change, east in product("01", (True, False),
                                                      (None, "0", "1", "010001110101"))]
            self.assertEqual(len({r.prior for r in records}), 1)
            self.assertEqual({r.samples[:4] for r in records}, {4*a})
            self.assertEqual({r.samples[4] for r in records}, set("0"+a))

    def test_single_veto_toggle(self):
        for bits in ("00", "01", "10", "11"):
            a, v = map(int, bits)
            x = replay(bits, distance=3)
            y = replay(bits, distance=3, change=True)
            self.assertEqual(x.commands[:19], y.commands[:19])
            self.assertEqual(y.flips, ((223, 1571),))
            self.assertEqual(x.prior, y.prior)
            self.assertEqual(y.contact, word(a, 1-v))
            self.assertEqual(y.generated, (a, a*(1-v)))
            self.assertEqual(y.alarm, 5221 if bits == "11" else None)
            self.assertEqual(y.launch, 311 if bits == "11" else None)
            self.assertEqual(x.alarm, 5247 if bits == "10" else None)

    def test_each_held_sample_is_necessary(self):
        for cut, east in product(range(10), (None, "01", "111001")):
            z = replay("10", cut=cut, east=east, backend="python")
            self.assertEqual(z.flips, ((180+13*cut, 498),))
            self.assertEqual(z.samples[:10], "1"*cut+"0"*(10-cut))
            self.assertIsNone(z.launch)
            self.assertIsNone(z.alarm)
        # The high value is also the ordinary clock's phase-10 value.
        field = Row("", 534, LEFT, RIGHT)
        _, values = sample(field, [(180+13*i, 498, 1) for i in range(10)], "python")
        self.assertEqual("".join(values), "1"*10)

    def test_bounds(self):
        for bits in ("0", "100", "x1"):
            with self.assertRaises(ValueError):
                encode(bits)
        with self.assertRaises(ValueError):
            encode("01", distance=0)
        for bits, mask in (("01", 1), ("10", 10), ("10", -1)):
            with self.assertRaises(ValueError):
                replay(bits, cut=mask)


if __name__ == "__main__":
    unittest.main()
