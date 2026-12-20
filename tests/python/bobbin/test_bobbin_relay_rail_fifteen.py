from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_fifteen import (
    PULSE, RECORDS, WIDTH, contacts, image, iterate, masks,
)


class TestFifteen(TestCase):
    def test_pulse_restores_both_records(self):
        start = masks(PULSE)
        for w in RECORDS:
            columns = list(iterate(start, w, WIDTH, 15))
            self.assertEqual(columns[-1], start)
            self.assertEqual(sum((h >> 14) << i for i, (_, h) in enumerate(columns)), w)

    def test_all_short_scripts(self):
        legal = 0
        for bits in product(("00", "01", "10", "11"), repeat=3):
            code = "".join(bits)
            values = [0]
            for b in bits:
                values.append(values[-1] + b.count("1") - 1)
            if min(values) < 0:
                with self.assertRaisesRegex(ValueError, "decrement at zero"):
                    contacts(code)
                continue
            legal += 1
            run = contacts(code)
            self.assertEqual([c.count for c in run], values)
            self.assertEqual([c.high for c in run], [int(x > 0) for x in values])
            self.assertEqual([c.bits for c in run], list(bits) + ["01"])
            self.assertTrue(all(a.tick < b.tick for a, b in zip(run, run[1:])))
        self.assertEqual(legal, 35)

    def test_independent_spatial_scan(self):
        code = "111101001000"
        raw = image(code + "01")
        for c in contacts(code):
            n = 5 + 474*c.step
            y = scans(raw, n+474, 45*c.step + 1)
            bits = "".join(str((y >> (n+i)) & 1) for i in (-1, 30, 267))
            self.assertEqual(bits, str(c.high) + c.bits)

    def test_high_count_both_directions(self):
        run = contacts("11"*24 + "10"*3 + "00"*24)
        self.assertEqual([c.count for c in run],
                         list(range(25)) + [24]*3 + list(reversed(range(24))))

    def test_validation(self):
        self.assertEqual(contacts("")[0].count, 0)
        for s in ("1", "010", "aa", "12"):
            with self.assertRaises(ValueError):
                contacts(s)
