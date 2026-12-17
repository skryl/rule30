import itertools
import unittest

from research.two_six.alert import two_six_alert as alert
from research.two_ray.overview.two_ray import EXAMPLE, State
from research.two_six.overview.two_six import initial, step, sweep


class AlertTest(unittest.TestCase):
    def test_all_program_and_gate_inputs(self):
        for yes, no, flip in itertools.product(range(2), repeat=3):
            for a, b in ((0, 0), (0, 1), (1, 0)):
                bits = alert.header(yes, no, a, b)
                times, at13 = alert.probe(bits, 0, flip)
                flag = int(not (a or b)) ^ flip
                self.assertEqual(times, [13] if (yes if flag else no) else [])
                self.assertEqual(at13 & 3, flag | 2)

    def test_every_exit(self):
        for op, mode in (("decX", "half"), ("decY", "third")):
            table = ((op, 1, 0), ("halt",))
            for x, y, flip in itertools.product(range(4), range(4), range(2)):
                record = initial(table, State(0, x, y))
                times, result = alert.cycle(table, record, flip)
                positive = bool(x if op == "decX" else y) ^ bool(flip)
                self.assertEqual(result[1:], (int(positive), sweep(mode if positive else "stay", record[1])))
                self.assertEqual(times, [13] if positive else [])

    def test_repeat_with_external_installation(self):
        for table in [EXAMPLE, (("incX", 1), ("incY", 0)), (("halt",),)]:
            record = initial(table, State(0, 2, 1))
            for _ in range(10):
                times, result = alert.cycle(table, record)
                record = step(table, record)
                self.assertEqual(record, result[1:])
                self.assertEqual(times, [13] if table[record[0]][0] == "halt" else [])

    def test_unpacked_both_runs(self):
        table = (("decY", 1, 0), ("halt",))
        record = initial(table, State(0, 0, 1))
        bits, count = alert.install(table, record)
        for flip in (False, True):
            lo = -19-16*count
            live = {lo+i for i in range(bits.bit_length()) if bits >> i & 1}
            hits, trace = [], []
            for t in range(14+8*count):
                if t == 1:
                    self.assertIn(6, live)
                    if flip:
                        live.remove(6)
                if t <= 13 and tuple(i in live for i in range(4)) == (1, 0, 0, 1):
                    hits.append(t)
                if t >= 21 and (t-13) % 8 == 0:
                    trace.append(int(11-t in live))
                live = {j for j in range(min(live)-1, max(live)+2)
                        if (j-1 in live) ^ (j in live or j+1 in live)}
            self.assertEqual(alert.cycle(table, record, flip), (hits, alert.decode(trace, len(table))))

    def test_window_matters(self):
        # The unchanged zero exit loops. The same fixed word later appears at tick 38.
        table = (("decY", 1, 0), ("halt",))
        bits, n = alert.install(table, initial(table, State(0, 0, 0)))
        hits = []
        for t in range(39):
            if bits >> (19+16*n-t) & 15 == 9:
                hits.append(t)
            bits = alert.frame(bits)
        self.assertEqual(hits, [38])
