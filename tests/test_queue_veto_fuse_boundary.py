import unittest

from research.compass_queue.flare.compass_queue_flare import bit


def cost(phase):
    total = peak = 0
    for _ in range(143):
        retreat = 1-int(bit(phase-1))
        total += 2*retreat-1
        peak = max(peak, total)
        phase = (phase+39-retreat) % 143
    return peak


class BoundaryTests(unittest.TestCase):
    def test_no_six_blanks(self):
        for phase in range(143):
            self.assertIn("1", "".join(bit(phase+i) for i in range(6)))

    def test_retreat(self):
        weights = [cost(k) for k in range(143)]
        self.assertEqual(max(weights), 6)
        for k in range(143):
            retreat = 1-int(bit(k-1))
            target = (k+39-retreat) % 143
            self.assertLessEqual(2*retreat+weights[target], 1+weights[k])
        self.assertEqual(sum(v << (4*k) for k, v in enumerate(weights)),
                         0x32026420310314204203153142042131531426431315310204253153102642031532020420315320204203153142642131531420421015314204213153142042531531020420315)
