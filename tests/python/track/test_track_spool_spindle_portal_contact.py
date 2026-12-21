"""End-to-end, no-intervention checks for the generated contact gate."""

from itertools import product
from unittest import TestCase, main

from research.track.spool import spindle_portal_contact as contact


class Contact(TestCase):
    def test_inputs(self):
        for i in range(4):
            board = contact.layout(i, 2)
            n = 2 << i
            base = board.load(0, 0)
            self.assertEqual((base.start, len(base.data)),
                             (-3-board.dist, 2563+713*n+board.dist))
            for a, b in product(range(2), repeat=2):
                row = board.load(a, b)
                diff = [k for k, (x, y) in enumerate(zip(base.data, row.data), base.start)
                        if x != y]
                self.assertEqual(diff, [board.ray]*b+[2559+713*n]*a)

    def test_every_branch(self):
        self.assertEqual([contact.distance(i) for i in range(7)], [2, 3, 4, 6, 7, 14, 15])
        for i, visits, b in product(range(4), range(1, 4), range(2)):
            board = contact.layout(i, visits)
            out = [contact.replay(board, a, b) for a in range(2)]
            self.assertEqual(out[0].prior, out[1].prior)
            self.assertEqual(out[0].history, out[1].history)
            self.assertEqual(out[0].output != out[1].output,
                             bool(board.dist % 2 or not out[0].selected))
            for a, t in enumerate(out):
                self.assertEqual(t.history, tuple((b ^ (k % 2), b ^ ((k+1) % 2))
                                                  for k in range(visits)))
                self.assertEqual(t.selected, t.history[-1][1])
                self.assertEqual(t.emitted, 1-a)
                self.assertEqual(t.date, board.end+board.dist//2+2)
                self.assertEqual(t.site, t.date+board.target)
                gate = (t.emitted ^ ((board.dist//2) % 2)) | (t.selected & (1-board.dist % 2))
                self.assertEqual(t.output, t.prior ^ gate)

    def test_late_raw_product(self):
        board = contact.layout(2, 2)
        for a, b in product(range(2), repeat=2):
            t = contact.replay(board, a, b)
            self.assertEqual((t.date, t.site, t.output), (5858, 5851, a & (1-b)))


if __name__ == "__main__":
    main()
