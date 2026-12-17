import os
import random
import unittest

from research.tag_relay_apex.pin import tag_relay_apex_pin as pin


class PinTests(unittest.TestCase):
    def test_generated_and_injective(self):
        labels = set()
        for m, i in enumerate(pin.ENCODE):
            self.assertEqual(pin.MESSAGES[i] & 1, m & 1)
            labels.update(pin.ARRIVE[b][i] for b in range(2))
        self.assertEqual(labels, set(range(16)))

    def test_raw_receiver(self):
        for i in range(16):
            for b in range(2):
                _, label = pin.replay_landing(i, b, "100111"*6, right="01110")
                self.assertEqual(label, pin.ARRIVE[b][i])

    def test_dual_tables(self):
        rng = random.Random(42512)
        for _ in range(16):
            table = [tuple(rng.randrange(16) for _ in range(2)) for _ in range(8)]
            code = "".join(pin.compile(table))
            rank = len({t for pair in table for t in pair})
            self.assertEqual(code.count("F"), 16-rank)
            for m, i in enumerate(pin.ENCODE):
                for b in range(2):
                    result = pin.switch.act(code, pin.ARRIVE[b][i])
                    self.assertEqual(pin.LIFT[result], table[m][b])

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            pin.compile(pin.FIFO[:-1])
        with self.assertRaises(ValueError):
            pin.compile([(0, 16)]*8)
        with self.assertRaises(ValueError):
            pin.replay(0, [pin.FIFO], flips=(1,))

    @unittest.skipUnless(os.environ.get("APEX_PIN_FULL"), "full stationary orbit")
    def test_same_board_both_bits(self):
        for edits in ((), (0,)):
            r = pin.replay(3, (pin.FIFO,), "110010"*8, flips=edits, left="10", right="101")
            self.assertEqual((r.duration, r.samples), (541959, (1,)))
            self.assertEqual(r.final, pin.ENCODE[1 if edits else 5])

    @unittest.skipUnless(os.environ.get("APEX_PIN_BURST"), "six physical returns")
    def test_three_writes(self):
        r = pin.replay(3, (pin.FIFO,)*6, "011110", flips=(0, 2), left="110", right="10101")
        self.assertEqual((r.duration, r.samples), (3251754, (1, 1, 0, 0, 1, 1)))
        self.assertEqual(r.final, pin.ENCODE[6])


if __name__ == "__main__":
    unittest.main()
