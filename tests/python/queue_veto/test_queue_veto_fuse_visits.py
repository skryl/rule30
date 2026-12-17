import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuse_visits.queue_veto_fuse_visits import BLOCK, ORIGIN, certificate, checked
from research.general.rule30.rule30 import Row


def hits(phase, patch, ticks):
    left = "".join(bit(phase-1-i) for i in range(143))
    x = Row(patch, 0, left)
    windows = [(t, -t, 2*t+1) for t in range(ticks+1)]
    _, rows = sample(x, windows)
    answer = []
    for (t, a, _), cells in zip(windows, rows):
        diffs = [i+a for i, cell in enumerate(cells)
                 if cell != bit(phase+39*t+a+i)]
        if diffs and diffs[0] == t:
            answer.append(t)
    return answer


class ContactTests(unittest.TestCase):
    def test_regeneration(self):
        labels = checked()
        self.assertEqual(certificate(), labels)
        self.assertEqual(len(set(labels)), 1612)
        self.assertEqual(max(x % 64 for x in labels), 38)
        for slow, maximum in ((0, 12), (1, 8)):
            masks = [x >> 13 for x in labels if (x >> 12) % 2 == slow]
            self.assertTrue(all(v < 1 << (maximum*BLOCK) for v in masks))
            self.assertTrue(any((v >> (ORIGIN+(maximum-1)*BLOCK)) & 1 for v in masks))

    def test_eight_contacts(self):
        patch = "1110111010011011101011110011011101110110100111101010101010"
        self.assertEqual(hits(107, patch, 28), [0, 2, 14, 21, 23, 25, 27, 28])
