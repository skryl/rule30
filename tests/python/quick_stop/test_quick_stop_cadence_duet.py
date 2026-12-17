import unittest

from research.quick_stop.cadence_duet.quick_stop_cadence_duet import INPUT, SINGLE, SUPPORT, UNFOLD, replay, seed


class DuetTests(unittest.TestCase):
    def compare(self, word="01", **kwargs):
        trace = replay(word, **kwargs)
        reference = replay(word, "python", **kwargs)
        self.assertEqual(trace.clock, reference.clock)
        self.assertEqual(trace.events, reference.events)
        return trace

    def test_ordinary(self):
        self.assertEqual(INPUT, (48, 45))
        self.assertEqual(seed("00"), SUPPORT)
        self.assertEqual(seed("11") ^ SUPPORT, (1 << 47) | (1 << 44))
        for word, chain, t in (("00", ("00", "0", ""), 175),
                               ("01", ("01", "1")*6, None),
                               ("10", ("10", "00", "0", ""), 175),
                               ("11", ("11", "10", "001", "01", "1", "0", ""), 461)):
            run = self.compare(word)
            self.assertEqual(tuple(e.tape for e in run.events), chain)
            self.assertEqual(run.alarm, t)
            self.assertTrue(all(e.site == 48+11*j for j, e in enumerate(run.events)))

    def test_vertical(self):
        for key in range(32):
            z = 32+key
            column = 0
            for t in range(5):
                column |= ((z >> (4-t)) & 1) << t
                z ^= (z >> 1) | (z >> 2)
            self.assertEqual(UNFOLD[column], key)

    def test_window(self):
        for beat in (*range(8), 11, 35, 36, 57):
            run = self.compare(exchange=beat, turns=beat+7)
            self.assertEqual(run.events[-1].tick, 22*(beat//2+1))
            self.assertEqual(run.events[-1].tape, "")
            self.assertEqual(run.alarm, SINGLE[beat] if beat < 6 else None)

    def test_restored(self):
        original = replay().events
        for beat in (0, 2, 4):
            run = self.compare(exchange=beat, repair=True)
            self.assertEqual(run.events[beat].tape, "00")
            self.assertEqual(run.events[beat+1:], original[beat+1:])
            self.assertIsNone(run.alarm)

    def test_bit_stream(self):
        for bits in ("", "00000", "1010", "10010111010001010100101"):
            run = self.compare(stream=bits, turns=2*len(bits)+7)
            self.assertEqual([e.tape for e in run.events[:2*len(bits):2]],
                             ["0"+b for b in bits])
            self.assertTrue(all(e.tape == "1" for e in run.events[1::2]))
        with self.assertRaises(ValueError):
            replay("11", exchange=4)
        with self.assertRaises(ValueError):
            replay(exchange=1, repair=True)
        with self.assertRaises(ValueError):
            replay(stream="002")
