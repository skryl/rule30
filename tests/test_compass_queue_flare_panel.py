"""All-tape cyclic tag comparisons with the ordinary integer backend."""
import unittest

from research.compass_bell.crest_ribbon import compass_bell_crest_ribbon as ribbon
from research.compass_queue.flare_panel import compass_queue_flare_panel as panel
from research.general.rule30.rule30 import words


class PanelTest(unittest.TestCase):
    def test_operands(self):
        for w in words(6):
            x = panel.board(w)
            self.assertEqual((len(x.left), x.start, len(x.data), x.right),
                             (143, 9, 4647+1606*len(w), "0"))
            y = ribbon.board(w)
            copied = set()
            for k, (b, c) in enumerate(ribbon.layout(w)):
                base = ribbon.anchor(k)
                value = "".join(str(x[base+i]) for i in range(12, 18))
                self.assertEqual(value, b+c+(c+c+str(1-int(b)) if k % 2 else "111")+c)
                copied.update(base+i for i in range(14, 18))
            self.assertTrue(all(i+9 in copied for i, (a, b) in enumerate(zip(x.data, y.data))
                                if a != b))

    def test_replays(self):
        for w in words(4):
            r = panel.replay(w, True, "python", extra=0)
            mark, heads = ribbon.source(w, len(w)+2)
            self.assertEqual((r.first_mark, r.trials), (mark, len(heads)))
            self.assertEqual([e.pin_before for e in r.edits], [1-int(h) for h in heads])
            for e in r.edits:
                if e.pin_before:
                    self.assertEqual((e.direct, e.later), (e.tick, e.tick+16))
                else:
                    self.assertEqual((r.direct, r.later), (e.tick, e.tick+16))
                    self.assertEqual((e.direct, e.later), (None, None))
                    self.assertGreater(e.shield_states, 0)

    def test_dates(self):
        for word, result in {
            "": (None, None, None),
            "00": (None, None, None),
            "0101": (1, 24, 40),
            "0011": (None, None, None),
            "10": (4, 310, 326),
            "0011011011010": (25, 2312, 2328),
            "0011011011011": (None, None, None),
        }.items():
            r = panel.replay(word, False, "python")
            self.assertEqual((r.first_mark, r.direct, r.later), result)

    def test_domain(self):
        with self.assertRaises(ValueError):
            panel.replay("102")
        with self.assertRaises(ValueError):
            panel.replay("", extra=-1)


if __name__ == "__main__":
    unittest.main()
