"""Read a second head from a physical cyclic tag output."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import number
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_reader import (
    Report, bank, bit, code, compact, invert, observe, packet, stop2,
)


class TestTagReader(TestCase):
    def check(self, rules, head, size, bias, result):
        x, base = compact(rules, 0, head)
        self.assertEqual((x.start, x.left, x.right), (-2, "0", "0"))
        self.assertEqual((len(x.data), base), (size, bias))
        self.assertEqual(observe(x, base, rules)[1], result)

    def test_read_written_one(self):
        for b, result in enumerate([Report(1, None, True), Report(2, 6, False)]):
            self.check(("1",), b, 228155, 12197, result)
        self.assertEqual(bit(12197, 1), (183283, 183284, 1))
        self.assertEqual(packet(12197, 1), (183306, 183304, 3))

    def test_read_written_zero(self):
        self.check(("0",), 1, 255012, 13629, Report(3, 3, True))

    def test_skip_empty_appendant(self):
        self.check(("1", ""), 1, 467874, 24935, Report(2, 1, True))

    def test_keep_suffix(self):
        self.check(("11",), 1, 281869, 15061, Report(4, 6, False))

    def test_tape_and_payload(self):
        rules = ("00", "1", "", "10", "001", "")
        for length in range(4):
            add, next_bank = bank(rules, length)
            for b, letters, r in product("01", product("01", repeat=length), range(len(rules))):
                tail = "".join(letters)
                token = len(rules)*number(b+invert(tail))+r
                q, digit = divmod(token, len(add))
                t = tail + (rules[r] if b == "1" else "")
                payload = rules[(r+1) % len(rules)]
                self.assertEqual(q+add[digit], code(t))
                self.assertEqual(next_bank[digit], code(payload)-1)
                if t:
                    self.assertEqual(code(t)//2, code(t[1:]))
                    fire = t[0] == "1" and bool(payload)
                    out = t[1:] + (payload if fire else "")
                    self.assertEqual(code(out), code(t)//2 +
                                     ((next_bank[digit] if fire else 0) << (len(t)-1)))

    def test_no_post_marker_assumptions(self):
        for x, y, z in product([False, True], repeat=3):
            self.assertTrue(stop2(False, x, y, z))
            self.assertEqual(stop2(True, False, x, y), not y)
            self.assertTrue(stop2(True, True, False, False))
            self.assertFalse(stop2(True, True, True, x))


if __name__ == "__main__":
    main()
