import unittest

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import Receiver, clock, decode, reports, terminal
from research.double_relay_bobbin_track.latch_cache.double_relay_bobbin_track_latch_sparse import strobe_hit, strobe_record, strobe_reports
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


class SparseTests(unittest.TestCase):
    def test_every_pair(self):
        for payload, word in (("010", "00100"), ("010", "00000"), ("11010001", "011")):
            dates = [p.launch for p in clock(payload, word, 263)]
            states = latch(payload).program.states(encode(word), len(dates)-1)
            count = 0
            for i, (_, tape) in enumerate(states):
                count += 1
                for j in range(i+1, len(dates)):
                    gap = (dates[j]-dates[i]) << ((i+3*j) % 137)
                    self.assertEqual(decode(gap), None if j-i < 20 else tape[:20])
            self.assertEqual(count, len(dates))

    def test_dropped_launches(self):
        keep = (0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049)
        for word, hits in (("00100", ()), ("00000", (8, 10, 11, 12))):
            dates = [p.launch for i, p in enumerate(clock("010", word, keep[-1])) if i in keep]
            for shift in (0, 1, 23, 499):
                self.assertEqual(tuple(reports(1789+(d << shift) for d in dates)), hits)
            earlier = decode(dates[-1]-dates[8])
            self.assertEqual(terminal(earlier), bool(hits))
            if hits:
                self.assertEqual(earlier, "0000000000000100000")
                self.assertEqual(tuple(reports(dates[-2:])), (1,))

    def test_phase_unknown(self):
        dates = [p.launch for p in clock("010", "0", 500)]
        for offset in range(40):
            for stride in (1, 2, 3, 19, 20, 21, 137):
                chosen = dates[offset::stride]
                step = (20+stride-1)//stride
                self.assertEqual(list(reports(chosen)), list(range(step, len(chosen), step)))

    def test_strobe_twenty_retained_intervals(self):
        # Strobe.detects compares the first and last read dates of each
        # 21-pulse window. The decoder receives no launch timestamps.
        for word in ("00000", "00100"):
            dates = [p.read for p in clock("010", word, 1240)]
            states = list(latch("010").program.states(encode(word), len(dates)-1))
            for stride in (1, 2, 17, 37):
                chosen = dates[::stride]
                expected = []
                for i in range(20, len(chosen)):
                    gap = (chosen[i]-chosen[i-20]) << (i % 19)
                    tape = states[(i-20)*stride][1]
                    self.assertEqual(strobe_record(gap // (gap & -gap)), tape[:20])
                    if terminal(tape):
                        expected.append(i)
                self.assertEqual(list(strobe_reports(chosen)), expected)
                self.assertEqual(bool(expected), word == "00000")

    def test_strobe_single_pair(self):
        # Strobe.exact_hit also characterizes the boundary at distance 19.
        for word in ("0", "1", "00000", "00100"):
            dates = [p.read for p in clock("010", word, 340)]
            states = list(latch("010").program.states(encode(word), len(dates)-1))
            for i, (_, tape) in enumerate(states):
                for j in range(i+1, min(len(dates), i+25)):
                    gap = (dates[j]-dates[i]) << ((i+j) % 61)
                    enough = j-i >= 20 or j-i == 19 and states[j][1][0] == "0"
                    self.assertEqual(strobe_hit(gap), terminal(tape) and enough)

    def test_strobe_date_cache(self):
        for word in ("0", "00000", "00100"):
            dates = [p.read for p in clock("010", word, 2000)]
            for keep in (range(2001), range(0, 2001, 23),
                         [i for i in range(2001) if (i*i+617) % 271 < 95]):
                chosen = [dates[i] for i in keep]
                hits = list(reports(chosen, strobe=True))
                if word == "00100":
                    self.assertEqual(hits, [])
                else:
                    self.assertTrue(hits)
                    self.assertTrue(all(j-i <= 39 for i, j in zip(hits, hits[1:])))
                    self.assertLessEqual(len(chosen)-hits[-1], 39)

    def test_bad_intervals(self):
        for gap in (0, -1):
            with self.assertRaises(ValueError):
                decode(gap)
        with self.assertRaises(ValueError):
            Receiver().pulse(-1)


if __name__ == "__main__":
    unittest.main()
