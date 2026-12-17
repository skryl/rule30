from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.mask.compass_queue_mask import PANEL, degree, masks, plan, strip, steps, tape, verify, weight, words


class TestCompassQueueMask(TestCase):
    def test_clocks(self):
        self.assertEqual(PANEL.header, "1010110111")
        self.assertEqual(PANEL.P, 4096)
        self.assertEqual(list(masks(2)), ["00", "10", "01", "11"])
        for m in range(1, 5):
            for mask in masks(3):
                for w in words(m):
                    d = launch(0, tape(w, mask))-launch(0, "0"*(3*m))
                    self.assertEqual(d, 2*weight(8, w)*weight(8**m, mask))
                    self.assertIn(2*weight(8, w), steps(m))
                    if "1" in mask:
                        self.assertEqual("1" in w, "1" in tape(w, mask))
                        self.assertIn(w, tape(w, mask))

    def test_first_contacts(self):
        p = plan(2)
        self.assertEqual((p.mask, p.clock.ray, p.clock.k, p.date), ("1", -32, 8, 28706))
        a = [p.inspect(w) for w in words(2)]
        self.assertEqual([r.terminal for r in a], [897024, 831488, 888832, 823296])
        self.assertEqual([r.reread for r in a], [None, 115126272, 115183616, 115118080])
        self.assertEqual([r.captured for r in a], [1, 0, 0, 0])

    def test_delay(self):
        for n in (0, 1):
            for delay in (0, 5, 33, 1024):
                p = plan(n, wait=delay)
                self.assertGreaterEqual(p.date, (112 << 5)+delay)
                for w in words(n):
                    self.assertEqual(p.inspect(w).captured, int("1" not in w))

    def test_degree(self):
        for n, suffix in ((0, ""), (1, ""), (2, ""), (1, "1")):
            for wait in (0, 2, 9, 1024):
                clock, date, table = degree(n, wait=wait, suffix=suffix)
                self.assertEqual(sum(table) % 2, 1)
                self.assertGreaterEqual(date, (112 << clock.k)+wait)
                for i in range(n):
                    self.assertTrue(any(b != table[j ^ (1 << i)] for j, b in enumerate(table)))
        clock, date, table = degree(1, suffix="1")
        for w, value in zip(words(1), table, strict=True):
            result = verify(clock, w+"1", 0, date)
            self.assertIsNotNone(result.reread)
            self.assertEqual(result.captured, value)

    def test_truth_tables(self):
        c = strip(8)
        phases = [launch(0, w) for w in words(2)]
        seen = {tuple(c.at(s+b) for b in phases) for s in range(len(c.clocks))}
        self.assertEqual(len(seen), 16)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            plan(2, r=-1)
        with self.assertRaises(ValueError):
            plan(1).inspect("00")
        with self.assertRaises(ValueError):
            verify(strip(5), "1", 0, 2)
