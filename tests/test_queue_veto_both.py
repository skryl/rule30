import unittest

from research.flare.first.flare_first import bit
from research.flare.tidepool.flare_tidepool import WEST
from research.general.orbits.orbits import sample
from research.queue_veto.both.queue_veto_both import BITS, DATE, DIST, DUE, PHASES, PORT, READS
from research.queue_veto.both.queue_veto_both import payload, source, stationary, train
from research.general.rule30.rule30 import Row


class GeneratedPair(unittest.TestCase):
    def test_single_seed_ranks(self):
        for j, distance in enumerate(DIST):
            self.assertEqual((train(0) ^ train(1 << j)).bit_length(), 16-distance)
        for a, b in BITS:
            lane = train(PHASES[2*a+b])
            self.assertEqual([(lane >> (15-d)) & 1 for d in DIST],
                             [a, 1-a, b, 1-b, a, b, 1])

    def test_cycles(self):
        self.assertEqual([source(a, b) for a, b in BITS],
                         [(True, 6, None), (False, 12, 5),
                          (False, 13, 6), (False, 22, 15)])

    def test_fixed_geometry(self):
        self.assertEqual((DATE, PORT, DUE), (10546, 337794, 686131))
        self.assertEqual(READS, ((512, 338322), (1280, 339088)))
        # This calibration happens to put the NOR at data bit 5.
        # The causal check below varies the later reads on each fixed row.
        for a, b in BITS:
            self.assertEqual(int(payload(a, b)[6+5]), int(not (a or b)))

    def test_two_edits(self):
        left = "".join(str(bit(134-i)) for i in range(143))
        reads = [(u, site-PORT+6) for u, site in READS]
        for a, b in BITS:
            x = Row(WEST+payload(a, b), 0, left)
            for i, j in BITS:
                edits = [r for r, active in zip(reads, (i, j)) if active]
                expected = int(not ((a ^ i) or (b ^ j)))
                self.assertEqual(stationary(a, b, i, j), expected)
                _, got = sample(x, [(*r, 1) for r in reads]+[(DATE, 6, 1)], flips=edits)
                self.assertEqual(got, [str(a), str(b), str(expected)])


if __name__ == "__main__":
    unittest.main()
