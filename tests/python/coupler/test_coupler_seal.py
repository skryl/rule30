import itertools
import unittest

from research.coupler.seal.coupler_seal import raw, unseal, trace


class SealTests(unittest.TestCase):
    def test_extract(self):
        for p, u in itertools.product(("", "0", "10110"), ("", "0", "110011")):
            original = raw(p)
            packet = raw(p+"1"+u)
            self.assertEqual(unseal(packet, len(original)), original)
            self.assertNotEqual(packet[:len(original)], original)
            self.assertEqual(packet[len(original)-1], "1")

    def test_from_wake(self):
        for p in ("", "10"):
            candidates = []
            for u, age, delay in itertools.product(("", "0", "1", "00", "11"),
                                                     (0, 3), (0, 2, 13)):
                data = raw(p+"1"+u)
                width = 40*age+len(data)+21+2*delay
                column = trace(data, age, delay, 450)
                self.assertEqual(column.index("1"), delay)
                for word, start, offset, span, other in candidates:
                    # Equal master age can still occur at two translated sites.
                    if (word, start+offset) == (u, age+delay):
                        continue
                    horizon = max(span, width)+144
                    self.assertNotEqual(other[:horizon], column[delay:delay+horizon])
                candidates.append((u, age, delay, width, column[delay:]))
