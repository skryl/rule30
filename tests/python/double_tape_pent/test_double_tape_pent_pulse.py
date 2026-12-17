"""A fixed causal mask tested at every tick, with no input phase."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.column.double_tape_pent_column import PERIOD, certificate, trace
from research.double_tape_pent.pulse.double_tape_pent_pulse import LAG, OFFSET, alarms, serial
from research.general.orbits.orbits import EXE


class Online(unittest.TestCase):
    def test_taps(self):
        a = list("0"*(2*LAG+3))
        a[0] = a[LAG] = a[2*LAG] = "1"
        self.assertEqual(list(alarms(iter(a))), [LAG, 2*LAG])
        for tap in (0, 101, 4680, 4781):
            b = a[:LAG+1]
            b[tap] = "1" if a[tap] == "0" else "0"
            self.assertEqual(list(alarms(b)), [])
        self.assertEqual(list(alarms(a[:LAG])), [])
        with self.assertRaises(ValueError):
            list(alarms("001-10"))

    def test_loading_counterexample(self):
        self.assertEqual(certificate((0, 0, 1, 1, 0))[2], (472,))


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_short_word_is_insufficient(self):
        # Input 2 becomes 1. The early occurrence is spurious.
        x = trace([(0, 0, 1, 1, 0)], 2, 2)
        self.assertEqual(x.alarms(), [482, PERIOD+482, PERIOD+1260])
        self.assertEqual(list(alarms(x.bits)), [PERIOD+OFFSET])

    def test_distinct_passes(self):
        outputs = [3, 1, 0, 4, 2, 0, 0, 1]
        x = trace([(q,)*5 for q in outputs], len(outputs), state=2)
        expected = [PERIOD*i+OFFSET for i, q in enumerate(outputs) if q == 0]
        self.assertEqual(list(alarms(x.bits)), expected)
        # The proof allows arbitrary bits in every loading interval.
        for pattern in ("0", "1", "01010101111", "001"):
            raw = list(x.bits)
            for i in range(len(outputs)):
                raw[i*PERIOD:i*PERIOD+1118] = (pattern*1118)[:1118]
            self.assertEqual(list(alarms(raw)), expected)

    def test_relay(self):
        for w, v in (("10", "1"), ("1", "01")):
            span = len(w)+len(v)+2
            n = span+len(v)+4
            hits = [OFFSET+i*PERIOD for i in range(len(v)+2, n)]
            self.assertEqual(serial(w, v, n), [])
            self.assertEqual(serial(w, v, n, 0), hits)
            self.assertEqual(serial(w, v, n, cycle=0), hits)
            self.assertEqual(serial(w, v, n, cycle=1), hits[span:])
        with self.assertRaises(ValueError):
            serial("01", "1", 2, cycle=1)
        with self.assertRaises(ValueError):
            serial("01", "1", 2, 0, cycle=0)


if __name__ == "__main__":
    unittest.main()
