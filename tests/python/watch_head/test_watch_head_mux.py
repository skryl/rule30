import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head.mux.watch_head_mux import (DOCK, PAD, PERIOD, RETURN, _INVERSE, _advance,
                            _word, background, code, parallel, replay, seed)

PAIRS = ("00", "01", "10", "11")


class Mux(unittest.TestCase):
    def test_inverse(self):
        for high, table in enumerate(_INVERSE):
            for byte, old in enumerate(table):
                self.assertEqual(_advance(old | high << 8, 1) & 255, byte)

    def test_guard(self):
        for pair in (*PAIRS, None):
            core = code(pair) if pair else PAD
            a, b = map(int, pair or "01")
            self.assertEqual((core >> 7 & 1, core >> 5 & 1), (a, b))
            for high in range(32):
                self.assertEqual(_advance(core | high << 24, 12) & 31, 17)
            for p, high in itertools.product((0, 1), range(64)):
                w = core | p << 25 | high << 26
                self.assertEqual(_advance(w, 11) & 1023, 30+16*b+128*p+512*(1-a))
                self.assertEqual(_advance(w, 12) & 255,
                                 17+32*(b ^ p)+64*p+128*(a ^ (1-p)))

    def test_raw_multiplexer(self):
        for a, b, p in itertools.product("01", repeat=3):
            for high in ("00", "10", "01", "11"):
                x = Row(f"10001{b}{p}{a}{high}", 0, "1010111", "110")
                _, (out,) = sample(x, [(4, 4, 2)], "python")
                self.assertEqual(out, "0" + (a, b)[int(p)])

    def test_seam(self):
        dock, ring = background()
        self.assertEqual((len(dock), len(ring)), (DOCK, PERIOD))
        base = seed(0, [])
        for n in range(5):
            cards = PAIRS[:n]
            x, y = (seed(p, cards) for p in (0, 1))
            self.assertEqual((x.left, x.right), (base.left, "0"))
            self.assertEqual(x.data[:-1], y.data[:-1])
            self.assertEqual((x[1], y[1]), (0, 1))
            for i in range(x.start-PERIOD, -1002-PERIOD*n):
                self.assertEqual(x[i], base[i])
        # Exercise the actual periodic exterior at many successive launches.
        replay(1, [], 200)

    def test_three_cards(self):
        for p in (0, 1):
            for cards in itertools.product(PAIRS, repeat=3):
                _, log = replay(p, cards)
                q = p
                for e in log:
                    old = cards[e.index] if e.index < 3 else "01"
                    self.assertEqual(e.address, q)
                    self.assertEqual(e.old, old)
                    self.assertEqual(e.written[1-q], old[1-q])
                    self.assertNotEqual(e.written[q], old[q])
                    self.assertEqual(e.sent, int(e.written[q]))
                    q = e.sent

    def test_single_site_edits(self):
        for p, card, field in itertools.product((0, 1), PAIRS, ("A", "B", "P", "early")):
            # Differing addresses propagate until the equal 00 pair.
            cards = ("01", card, "10", "01", "00", "01")
            _, base = replay(p, cards, backend="python")
            _, alt = replay(p, cards, backend="python", flip=(1, field))
            first = base[1]
            changed = alt[1]
            if field == "early":
                self.assertEqual(first.address, 1-changed.address)
                self.assertEqual(first.written, changed.written.translate(str.maketrans("01", "10")))
            else:
                self.assertEqual(first.written, changed.written)
                if field == "P":
                    self.assertEqual(changed.sent, int(first.written[1-first.address]))
                else:
                    self.assertEqual(changed.sent ^ first.sent, int(field == "AB"[first.address]))
            for i in range(2, len(base)):
                self.assertEqual(base[i].address != alt[i].address,
                                 first.sent != changed.sent and i <= 4)

    def test_default_continuation(self):
        for p in (0, 1):
            _, log = replay(p, [], 24)
            _, alt = replay(p, [], 24, flip=(0, "AB"[p]))
            self.assertTrue(all(x.address != y.address for x, y in zip(log[1:], alt[1:])))

    @unittest.skipUnless(EXE.is_file(), "large replay needs make orbit_fast")
    def test_concurrent_return(self):
        x = seed(0, ("11", "01"))
        self.assertEqual(x.data[-50:-2], _word(0xCA21F9BCA45F, 48))
        original = ["10001100", "00", "10001101", "01"]
        changed = ["10001100", "01", "10001010", "00"]
        fresh = ["10001010", "00", "10001101", "01"]
        for field in (None, "A", "P", "B"):
            _, trace = parallel(field)
            self.assertEqual([w for _, _, w in trace[:4]], original)
            self.assertEqual([w for _, _, w in trace[4::2]], changed if field in ("A", "P") else original)
            self.assertEqual([w for _, _, w in trace[5::2]], fresh)
            for (t, j, _), (u, k, _) in zip(trace[4::2], trace[5::2]):
                self.assertEqual((t, j-k), (u, 24*(RETURN // 16)))

    def test_errors(self):
        for pair in ("", "0", "000", "03", "aa"):
            with self.assertRaises(ValueError):
                seed(1, [pair])
        with self.assertRaises(ValueError):
            seed(2, [])
        with self.assertRaises(ValueError):
            replay(0, [], 0)
        with self.assertRaises(ValueError):
            replay(1, [], flip=(0, "Z"))
        with self.assertRaises(ValueError):
            parallel("early")
