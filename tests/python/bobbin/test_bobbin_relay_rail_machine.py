from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_machine import (
    DEBIT, WIDTH, Value, move, observe, record, seed,
)


class TestMachine(TestCase):
    def test_complete_table_set(self):
        pairs = [b+d for b, d in product("01", "-=+")]
        records = set()
        for x, y in product(pairs, repeat=2):
            code = ["0+1+", x+y]
            records.add(record(x+y))
            starts = [seed(b, code) for b in (0, 1)]
            self.assertEqual(starts[0] ^ starts[1], 1 << 28)
            for b, pair in enumerate((x, y)):
                with self.subTest(table=x+y, bit=b):
                    expected = Value("-=+".index(pair[1]), int(pair[0]))
                    run = observe(starts[b], 2)
                    self.assertEqual([r.value for r in run], [Value(0, b), Value(1, b), expected])
                    for r in run:
                        self.assertEqual(r.inverted_bit, 1-r.value.bit)
                        self.assertEqual(r.zero, int(r.value.count == 0))
        self.assertEqual(len(records), 36)

    def test_launch_and_restore(self):
        code = ["1+0+", "1-0+"]
        n = 44 + WIDTH*2
        x, y = (seed(b, code) for b in (0, 1))
        self.assertEqual((move(x, 1) ^ move(y, 1)) % (1 << n), 3 << 28)
        self.assertEqual((move(x, 2) ^ move(y, 2)) % (1 << n), 1 << 28)
        a = scans(move(x, 2), n, 1)
        self.assertEqual(a >> 44, record(code[0]) | (record(code[1]) << WIDTH))
        after = scans(a, n, DEBIT)
        run = observe(x, 2)
        self.assertEqual(after >> (run[1].ray+1), record(code[1]))
        self.assertEqual(scans(after, n, DEBIT+1) >> run[2].ray, run[2].zero)
        self.assertLess(run[1].tick(1), run[2].tick(45))

    def test_feedback(self):
        code = ["0+1=", "1=0+", "0-1+", "1+1="]
        a, b = (seed(bit, code) for bit in (0, 1))
        self.assertEqual([r.value for r in observe(a, len(code))],
                         [Value(0, 0), Value(1, 0), Value(1, 1), Value(2, 1), Value(2, 1)])
        self.assertEqual([r.value for r in observe(b, len(code))],
                         [Value(0, 1), Value(0, 1), Value(1, 0), Value(0, 0), Value(1, 1)])
        self.assertEqual(observe(seed(0, []), 0)[0].value, Value(0, 0))

    def test_invalid(self):
        for table in ("0011", "", "00+1+", "1+2-"):
            with self.assertRaisesRegex(ValueError, "invalid table"):
                record(table)
        with self.assertRaisesRegex(ValueError, "decrement at zero"):
            observe(seed(0, ["0-1="]), 1)
        with self.assertRaisesRegex(ValueError, "one bit"):
            seed(3, [])
        with self.assertRaisesRegex(ValueError, "negative"):
            observe(0, -1)
