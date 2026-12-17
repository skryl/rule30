import unittest
from itertools import product

from research.flare.bobbin.flare_bobbin import age, check, exchange, fuel, install, replay, value
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load, pop
from research.general.rule30.rule30 import words


class FlareBobbin(unittest.TestCase):
    def test_exchange_and_progress(self):
        seen = set()
        for q in range(5):
            for m in range(5):
                for rs in product(range(5), repeat=m):
                    s = State(q, rs)
                    z = fuel(s)
                    self.assertNotIn(z, seen)
                    seen.add(z)
                    self.assertEqual(exchange((z >> 32) ^ 0xEB), value(s))
                    self.assertEqual(value(s) % 4 == 0, not rs)
                    if rs:
                        self.assertGreater(age(1, pop(s)), age(0, s))

    def test_arbitrary_upper_bits(self):
        self.assertEqual(check(), 32)

    def test_taps(self):
        for w in words(5):
            r = replay(1, w, through=350)
            self.assertEqual(r.visits[0].empty, "1" not in w)

    def test_contacts(self):
        a, b = install(0, load("0")), install(0, load("1"))
        self.assertEqual([i for i in range(-144, 180) if a[i] != b[i]], [41])
        for engine in ("auto", "python"):
            hit = replay(0, load("0"), backend=engine)
            live = replay(0, load("1"), backend=engine)
            self.assertEqual([v.tick for v in hit.visits], [0, 129, 265])
            self.assertEqual([v.empty for v in hit.visits], [False, False, True])
            self.assertEqual(hit.first_00_end, 1348)
            self.assertIsNone(live.first_00_end)

    def test_false_positive(self):
        self.assertEqual(replay(0, "01000", through=450).first_00_end, 402)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, "0", through=12)
        with self.assertRaises(ValueError):
            install(-1, "0")
