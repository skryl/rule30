"""The literal gate, all NAND samples and the two stationary detector layouts."""

import unittest

from research.bobbin.relay.bobbin_relay_fold import (
    EXE, INVERSE_EXE, PERIOD, PIN, STRIDE, cut, encoder, program, replay, schedule, source,
)


class Schedule(unittest.TestCase):
    def test_addresses(self):
        for n in (0, 1, 2, 301):
            events = schedule(n)
            self.assertEqual(len(events), 2+3*n)
            self.assertTrue(all(a < b for (a, _), (b, _) in zip(events, events[1:])))
            self.assertEqual(events[0], (5525, 7))
            self.assertEqual(events[-1], (75063+STRIDE*n, 3))
            self.assertEqual(cut(n), 2225-STRIDE*n)
        self.assertEqual(program("01"), "NNNNNCNN")
        self.assertEqual(PIN, (13, 2562))

    def test_invalid(self):
        for bits in ("", "1", "10a"):
            with self.assertRaises(ValueError):
                encoder(bits)
        with self.assertRaises(ValueError):
            encoder("001", strips=True, full=True)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_gate_and_both_diagnostics(self):
        rows = [encoder(bits) for bits in ("00", "01", "10", "11")]
        a, b, c, d = (int(x.data, 2) for x in rows)
        self.assertEqual(a ^ b, 1 << 9)
        self.assertEqual(a ^ c, 1 << 11)
        self.assertEqual(a ^ b ^ c ^ d, 0)
        for bits in ("00", "01", "10", "11"):
            hit = bits == "11"
            r = replay(bits, scan=True)
            self.assertEqual(r.gates, "01" if hit else "10")
            self.assertEqual(r.head, hit)
            self.assertEqual(r.column, (76027, 145564) if hit else ())
            self.assertEqual(source(bits, r) is not None, hit)
        for bits in ("01", "11"):
            r = replay(bits, flip=True, scan=True)
            self.assertEqual(r.column, () if bits == "11" else (76027, 145564))
            with self.assertRaises(ValueError):
                source(bits, r)

    def test_after_first_positive(self):
        r = replay("110", scan=True)
        self.assertEqual(r.column, tuple(76027+PERIOD*i for i in range(5)))
        self.assertEqual(r.states, (2, 4, 4, 4, 4, 4))
        self.assertEqual(r.gates, "01101")
        self.assertEqual(source("110", r), 2608331594477331664597365)

    def test_isolated_strips(self):
        r = replay("101", scan=True, strips=True)
        self.assertEqual(r.column, (284638, 354175))
        self.assertEqual(r.gates, "10101")
        self.assertEqual(r.states, (3, 1, 0, 2, 4, 4))


if __name__ == "__main__":
    unittest.main()
