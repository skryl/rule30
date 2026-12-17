import unittest

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.latch_edge import double_relay_bobbin_track_latch_edge as edge
from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import detect, highs
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import source_bit


class EdgeEraseTests(unittest.TestCase):
    def test_one_erasure(self):
        for literal in (False, True):
            for delay in range(7):
                stream = list(highs("001", "00000000001", 160, literal=literal, delay=delay))
                self.assertEqual(list(detect(stream, literal=literal)), [])
                damaged = stream[:1]+stream[2:]
                self.assertEqual(list(detect(damaged, literal=literal)), [1])
                self.assertEqual(list(detect(damaged, literal=literal, delay=delay)), [1])

    def test_regenerated_prefix(self):
        layout = edge.Layout(deck.rows())
        for _, result in edge.script((("incX", 0),), deck.State(0, 0, 0), 8):
            root = result.word
            self.assertTrue(all(source_bit(layout, root, 8*j) for j in range(1461)))
            self.assertTrue(source_bit(layout, root, 8*1461+1))

    def test_phase_coverage(self):
        for literal in (False, True):
            observed = list(highs("001", "00000000001", 256, literal=literal))
            first, step = (4, 5) if literal else (1, 6)
            phases = [(first+step*j) % 7 for j in range(1461)]
            self.assertEqual([t % 7 for t in observed], phases[:len(observed)])
            for start in range(1455):
                self.assertEqual(set(phases[start:start+7]), set(range(7)))


if __name__ == "__main__":
    unittest.main()
