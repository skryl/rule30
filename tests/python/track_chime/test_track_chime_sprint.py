import os
import unittest

from research.track_chime.sprint.track_chime_sprint import D, FAR, FINAL, NEAR, Q, family, mismatch, octet, replay, route


class SprintTests(unittest.TestCase):
    def test_clocked_links(self):
        self.assertEqual(Q, 35*2**22)
        self.assertEqual((FAR.width, FAR.ticks), (D, Q))
        self.assertEqual((NEAR.width, NEAR.ticks), (D-1, Q))
        for j, h in enumerate(FINAL):
            self.assertEqual(h.ticks, Q+octet.ARRIVAL+2**20*j)
            self.assertEqual(h.width, D)
        for h in (FAR, NEAR, *FINAL):
            self.assertGreaterEqual(h.lane, 148)
            self.assertEqual((h.label(0), h.label(1)), (2, 15))

    def test_distances(self):
        for d in (D*D, D*D+1, D*D+D-1, D*(D+1), 2**500+783):
            for j in (0, 1):
                near, far, elapsed = route(d, j)
                self.assertTrue(0 <= near < D and far >= 0)
                self.assertEqual(near*NEAR.width+far*FAR.width+FINAL[j].width, d)
                self.assertEqual(near*NEAR.ticks+far*FAR.ticks+FINAL[j].ticks, elapsed)
                flight = elapsed-octet.ARRIVAL-2**20*j
                self.assertEqual(flight % Q, 0)
                self.assertLessEqual(436*flight, 1000*d)
                self.assertLessEqual(1000*d, 437*flight)

    def test_conflict(self):
        self.assertEqual(mismatch(0), (0, 0, 1))
        self.assertEqual(mismatch(1), (2, 1, 0))

    def test_family(self):
        for i in (0, 7, 500, 10**15):
            h = family(i)
            self.assertEqual(h.width, 1373+112*i)
            self.assertEqual(h.ticks, 23628+256*i)
            self.assertEqual(7*h.ticks-16*h.width, 143428)
            self.assertEqual((h.label(0), h.label(1)), (2, 15))

    def test_cascade(self):
        for b in (0, 1):
            h = family(3)
            _, x, t, i = replay(b, 3, 2, east="1000101", right="101")
            self.assertEqual((x, t), (280+2*h.width, 2*h.ticks))
            self.assertEqual(i, octet.HIGH if b else octet.LOW)

    @unittest.skipUnless(os.environ.get("SPRINT_FULL"), "larger raw spin stack")
    def test_example(self):
        for b in (0, 1):
            self.assertEqual(replay(b)[1:], (57653, 151628, octet.HIGH if b else octet.LOW))


if __name__ == "__main__":
    unittest.main()
