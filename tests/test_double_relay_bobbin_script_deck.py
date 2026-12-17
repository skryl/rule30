import itertools
import unittest

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, mark
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import read, source_bit
from research.two_ray.overview.two_ray import State


class DeckTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.layout = Layout(deck.rows())

    def test_all_scripts_and_padding(self):
        for k in range(8):
            for bits in itertools.product(range(2), repeat=k):
                encoded = deck.encode(bits)
                self.assertEqual(deck.decode(encoded), bits)
                self.assertEqual(deck.decode((0, 0)+encoded), bits+(0, 0))
        with self.assertRaises(ValueError):
            deck.encode((0, 2))

    def test_fixed_table(self):
        layout = self.layout
        self.assertEqual(len(layout.table), 486)
        self.assertEqual((layout.B, layout.N), (4096, 12885098496))
        self.assertEqual(layout.lengths, (12, 12, 8, 8, 12, 103080787972, 0, 0))
        for row in layout.table:
            for response in row.low, row.high:
                self.assertIn(len(response), (1, 2))
                self.assertTrue(all(0 <= t < 486 for t in response))

    def test_script_rewind_eof_and_all_three_registers(self):
        # Direct binary replay. Read three bits and read past the end,
        # then rewind after holding the script across two counter edits.
        p = (("read", 1, 8), ("read", 8, 2), ("read", 3, 8),
             ("read", 8, 4), ("inc", 1, 5), ("dec", 2, 6, 8),
             ("rewind", 7), ("dec", 3, 8, 8), ("halt",))
        layout = Layout(deck.rows(p))
        word = deck.initial(layout, 0, (0, 1, 0), (1, 0, 1))
        snapshots = [s for _, _, s in deck.run(layout, word, 20)]
        frames = [s for s in snapshots if s and s.marker == 12]
        self.assertEqual([s.pc for s in frames], list(range(9)))
        self.assertEqual([s.script() for s in frames[:5]],
                         [(1, 0, 1), (0, 1, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0)])
        self.assertEqual(frames[-1].state(), State(0, 1, 0))
        self.assertEqual(frames[-1].script(), (1, 0, 1))
        self.assertTrue(all(s.script(original=True) == (1, 0, 1) for s in frames))
        self.assertIsNone(snapshots[-1])

    def test_two_translations(self):
        start = (0, 0, 3)
        layout = self.layout
        words = [deck.initial(layout, 0, start, deck.tape(deck.fork(g)))
                 for g in (False, True)]
        self.assertEqual([word.bits for word in words], [901961752576]*2)
        a, b = (mark(read(layout, word)) for word in words)
        changed = [(i, u, v) for i, (u, v) in enumerate(zip(a, b)) if u != v]
        self.assertEqual(changed, [(21, 25, 16), (56, 37, 28)])
        for i, u, v in changed:
            start = sum(layout.N+layout.width[t] for t in a[:i])
            self.assertEqual(layout.width[u], layout.width[v])
            for j in (0, 16, 25, 37, 65536, 12_345_678, layout.N-1):
                for word, offset in zip(words, (u, v)):
                    pos = 8*(start+offset+j)
                    self.assertEqual(source_bit(layout, word, pos+1), layout.bit(j))
                    self.assertEqual(source_bit(layout, word, pos), 1-layout.bit(j))

    def test_fork_after_generated_rewind(self):
        for grow in (False, True):
            table = deck.fork(grow)
            checkpoints = []
            for t, result, snapshot in deck.replay(table, State(3, 0, 0), 69):
                if snapshot is None:
                    self.assertEqual((result.word.bits, result.word.blocks), (0, 0))
                    checkpoints.append((t, result.sweeps, None))
                elif snapshot.marker == 12 and snapshot.pc == 0:
                    self.assertEqual(snapshot.script(original=True), deck.tape(table))
                    if snapshot.script() == deck.tape(table):
                        checkpoints.append((t, result.sweeps, snapshot.state()))
            self.assertEqual(checkpoints,
                             [(0, 0, State(3, 0, 0)), (59, 899, State(0, 0, 0)),
                              (69, 1052, State(0, 1, 0)) if grow else (64, 2156, None)])

    def test_wide_initial_word(self):
        bits = deck.tape(deck.fork(True))
        word = deck.initial(self.layout, 0, (96, 100, 3), bits)
        s = deck.read(self.layout, word)
        self.assertEqual(s.state(), State(3, 96, 100))
        self.assertEqual(s.script(), bits)
        self.assertGreater(word.bits, 1 << 130)


if __name__ == "__main__":
    unittest.main()
