"""Single-cell trial and input comparisons with the ordinary integer backend."""
import unittest

from research.compass_bell.crest_relay import compass_bell_crest_relay as relay
from research.compass_queue.flare_cut import compass_queue_flare_cut as cut
from research.general.orbits.orbits import sample


class CutTest(unittest.TestCase):
    def test_slots(self):
        for n in range(1, 6):
            base = cut.board(relay.tape("0"+"1"*(n-1), "1"))
            self.assertEqual((len(base.left), base.start, len(base.data), base.right),
                             (143, 9, 1435+3212*n, "0"))
            for word in relay.words(n):
                row = cut.board(word)
                diff = [j+9 for j, p in enumerate(zip(row.data, base.data)) if p[0] != p[1]]
                expected = [cut.slot(n, j) for j, b in enumerate(word[::3])
                            if (b == "1") == (j == 0)]
                self.assertEqual(diff, expected)

    def test_trials(self):
        for n in range(1, 4):
            runs = [cut.replay(w, True, "python", extra=0) for w in relay.words(n)]
            self.assertEqual({r.first_mark for r in runs if r.first_mark is not None},
                             {3*(n+i)+1 for i in range(n+1)})
            self.assertEqual(sum(r.direct is None for r in runs), 1)
            for r in runs:
                self.assertEqual(r.trials, len(r.edits))
                if r.first_mark is None:
                    self.assertIsNone(r.later)
                    self.assertEqual(len(r.edits), 2*n+1)
                    misses = r.edits
                else:
                    self.assertEqual((r.direct, r.later), (cut.trial(r.trials-1), r.direct+16))
                    misses = r.edits[:-1]
                    veto = r.edits[-1]
                    self.assertEqual((veto.tick, veto.pin_before, veto.direct, veto.later),
                                     (r.direct, 0, None, None))
                    self.assertGreater(veto.shield_states, 0)
                for i, edit in enumerate(misses):
                    self.assertEqual((edit.tick, edit.pin_before, edit.direct, edit.later),
                                     (cut.trial(i), 1, cut.trial(i), cut.trial(i)+16))

    def test_delayed_choice(self):
        yes = cut.replay(relay.tape("0111", "0"), True, "python")
        no = cut.replay(relay.tape("0111", "1"), True, "python")
        self.assertEqual((yes.first_mark, yes.direct, yes.later), (25, 4600, 4616))
        self.assertEqual((no.first_mark, no.direct, no.later), (None, None, None))
        self.assertEqual(yes.edits[:-1], no.edits[:8])
        self.assertEqual((no.edits[8].direct, no.edits[8].later), (4600, 4616))

    def test_domain(self):
        for w in ("", "0", "1", "101", "0101", "00110"):
            with self.assertRaises(ValueError):
                cut.replay(w)
        self.assertEqual(cut.board("0101"), cut.board("0011"))
        _, rows = sample(cut.board(""), [(j, -2, 13) for j in range(501)], "python")
        self.assertEqual(cut.first(rows), (None, None))
        with self.assertRaises(ValueError):
            cut.shield("123")
        with self.assertRaises(ValueError):
            cut.slot(2, 3)


if __name__ == "__main__":
    unittest.main()
