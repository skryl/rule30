import unittest
from itertools import product

from research.transit.burst.transit_burst import (LAP, PERIOD, PORTS, RAILS, ROOT, WIDTH, Port, advance,
                           decode, pads, port, replay, samples, source, verify)


class BurstTest(unittest.TestCase):
    def test_program(self):
        path = ROOT / "Rule30" / "TransitBurstData.lean"
        lean = path.read_text()
        self.assertIn(f"def width := {WIDTH}", lean)
        self.assertIn(f"def pads : Nat := 0x{pads():x}", lean)
        for s, rail in enumerate(RAILS):
            self.assertIn(f"0x{rail:x}", lean)
            self.assertEqual(advance(rail, PERIOD), RAILS[1-s])
            for z in range(16):
                self.assertEqual(advance(advance(rail, 2) << 4 | z, PERIOD-2),
                                 RAILS[1-s] << 4 | z)

    def test_inputs(self):
        for p, h in product(PORTS, range(4)):
            x = source(p, h, 48)
            self.assertEqual(port(x, 48), p)
            self.assertEqual(decode(x, 48, 3), (p, h))
            self.assertEqual(advance(x, PERIOD), source(p.step(), h+p.carry, 48))
            with self.assertRaises(ValueError):
                port(advance(x, 2), 48)

    def test_gaps(self):
        for s, e, gap in [(0, 0, 1), (0, 1, 5), (1, 0, 7), (1, 1, 3)]:
            p = Port(s, 1, e, e, 0)
            q = p
            commands = []
            for i in range(8):
                self.assertEqual(q.carry, i == 0)
                if q.command:
                    commands.append(i)
                self.assertEqual(q.head, 1 if e else 3)
                q = q.step()
            self.assertEqual(commands, [0, gap])
            self.assertEqual(p, q)

    def test_feedback(self):
        p = Port(0, 1, 1, 1, 0)
        self.assertEqual(verify(p, 3, 40, "python"), (-6, -3, -5, -3, -9))
        rows = samples(source(p, 3, 16), WIDTH+16, LAP+2, "python")
        self.assertEqual([rows[t] >> 13 & 127 for t in (0, 2, 128, LAP, LAP+2)],
                         [0b1110000, 0b1101011, 0b1101101, 0b1110001, 0b1101010])

    def diagnostics(self, backend):
        left = 32
        for p in PORTS:
            rows = samples(source(p, 3, left), WIDTH+left, PERIOD+2, backend)
            if p.step().d:
                edited = rows[2] ^ (1 << (left+1))
                result = samples(edited, WIDTH+left, PERIOD, backend)
                self.assertEqual((rows[PERIOD] ^ result[PERIOD-2]) >> left, 2)
                self.assertEqual((rows[PERIOD+2] ^ result[PERIOD]) >> left & 1, 1)
            if p.carry:
                k = p.address
                bit = 1 << (left-k)
                for t in (2, PERIOD):
                    edited = rows[t] ^ bit
                    result = samples(edited, WIDTH+left, LAP-t, backend)
                    self.assertEqual(result[-1] >> (left-k) & 31, 16)

    def test_edits(self):
        self.diagnostics("python")

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        self.diagnostics("auto")
        for p in PORTS:
            if p.carry:
                self.assertEqual(verify(p, 3, 16), verify(p, 3, 16, "python"))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_whole_row(self):
        for p in PORTS:
            wait, a = p.next_rise()
            t = LAP*2-PERIOD*wait
            left = 2*(t+PERIOD)
            x, z = replay(a.word << left, WIDTH+left, (t, t+PERIOD), "auto")
            self.assertEqual(x, source(p, 1, left))
            self.assertEqual(z, source(p.step(), 1+p.carry, left))


if __name__ == "__main__":
    unittest.main()
