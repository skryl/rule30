"""Physical checks for the simultaneous counter hierarchy on one row."""

from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_chain as chain


def record(words, taps, i, t):
    start, handoff, end = (words[chain.gate(k, t)] for k in range(i, i+3))
    a, b, c = taps[i:i+3]
    return (start >> a & 1, start >> b & 1, handoff >> b & 1,
            handoff >> c & 1, end >> c & 1)


class SwitchDriveTest(TestCase):
    def examples(self, words):
        # Both new values are actual flips at payload index 9. They
        # select opposite writes to the same old value at index 13.
        self.assertEqual(record(words, (7, 9, 13), 0, 3), (1, 1, 0, 0, 0))
        self.assertEqual(record(words, (7, 9, 13), 0, 5), (1, 0, 1, 0, 1))

    def test_active(self):
        words, = chain.trace([19], 142)
        self.examples(words)

    @skipUnless(getenv("RULE30_PRIME_DRIVE") == "1", "set RULE30_PRIME_DRIVE for long replays")
    def test_uninterrupted(self):
        _, words, _ = chain.switch.observations(0, 19, 142, "auto", width=32)
        self.examples(words)
        self.assertEqual(chain.trace([19], 142)[0], words)

    @skipUnless(getenv("RULE30_PRIME_DRIVE") == "1", "set RULE30_PRIME_DRIVE for long replays")
    def test_all_histories(self):
        # Two full periods at the largest rank. Keep the next higher
        # digit independent of the generated control and the old target.
        words, = chain.trace([19], chain.gate(4, 127))
        taps = []
        for i in range(6):
            diff = words[16 << i] ^ words[0]
            taps.append((diff & -diff).bit_length()-1)
        self.assertEqual(taps, [7, 9, 13, 14, 18, 21])
        for i in range(3):
            size = 1 << (i+4)
            phases = {}
            signs = {}
            for t in range(2*size):
                phase, before, bit, old, after = record(words, taps, i, t)
                if before == bit:
                    continue
                previous = chain.decisions(words, taps[:i+1], t)
                high = words[chain.gate(i+1, t)] >> taps[i+3] & 1
                sign = after ^ bit ^ old
                self.assertEqual(signs.setdefault(previous, (phase, sign)), (phase, sign))
                label = previous, bit, old, high
                phases.setdefault(label, []).append(t)
            self.assertEqual(set(phases), set(product(range(1 << i), range(2), range(2), range(2))))
            for visits in phases.values():
                self.assertEqual(len(visits), 2)
                self.assertEqual(visits[1]-visits[0], size)
