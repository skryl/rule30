"""Physical boundary and inverse-word checks."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_reread as guard
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_return as transfer
from research.general.orbits.orbits import EXE


class ReturnTests(unittest.TestCase):
    def test_input_equations(self):
        for n in range(9):
            for i in range(n+1):
                for j in range(n+1):
                    k, m, shift = transfer.scale(n, i, j)
                    self.assertEqual(155*k + 189*m + 634, transfer.bias(n) + i + j)
                    self.assertEqual(shift+j, 23*k + 10 + 30*m)
                    self.assertLessEqual(m, 34*k)
        with self.assertRaises(ValueError):
            transfer.scale(1, 0, 2)

    def test_receiver(self):
        row = transfer.initial(0, 0, 0, 0)
        self.assertEqual(row.start, -958)
        self.assertEqual(int(row.data[:51], 2), 0x55F68C349EAE1)
        self.assertTrue(all(row[k] == int(k % 2 == 0) for k in range(-1127, -958)))
        self.assertEqual(row.right, "0")

    def test_arm(self):
        # Exactly the earlier physical pair through the end of the guard.
        for b in (0, 1):
            for c in (0, 1):
                row = transfer.launch(1, 0, 32, b, c)
                self.assertEqual(row.data[51:], guard.pair(b, c).data)
                hit = transfer.observe(row, 787, 1, horizon=64)
                self.assertEqual(hit.modified_zero, b)
                self.assertEqual(hit.pulses, 850-b)
                self.assertEqual(hit.marker, c)
                self.assertEqual(hit.first, "0010" if b+c == 0 else "0000")
                self.assertGreater(len(hit.returns), 1)

    def test_forward(self):
        for c in (0, 1):
            row = transfer.initial(0, 0, 0, c)
            hit = transfer.observe(row, 634, 0)
            transfer.expect(0, 0, 0, c, hit)
            self.assertEqual((hit.tick, hit.site), (10501, 9550))
            self.assertEqual(len(hit.returns), 13)

    def test_word_without_address(self):
        for c in (0, 1):
            row = transfer.initial(0, 0, 0, c)
            for t in (30, 31):
                word = transfer.read_word(row, t)
                age = 15*16 + (27 if c else 35) - 28 + t
                self.assertFalse(transfer.marked(transfer.previous(word, age-1)))
                self.assertTrue(transfer.marked(transfer.previous(word, age)))
                if EXE.with_name("preload_fast").is_file():
                    self.assertEqual(transfer.decode(word), (0, 0, c, t))

    @unittest.skipUnless(EXE.with_name("preload_fast").is_file(), "needs preload_fast")
    def test_later_word(self):
        row = transfer.initial(0, 0, 0, 1)
        word = transfer.read_word(row, 10600)
        self.assertEqual(transfer.decode(word), (0, 0, 1, 10600))


if __name__ == "__main__":
    unittest.main()
