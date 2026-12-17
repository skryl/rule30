import unittest
from itertools import product

from research.double_tape_pent.radix_register.double_tape_pent_radix_register import (
    COPY, HOLD, KEEP, PAIRS, PARITY, PERIOD, PHASE, SWAP, delayed, replay,
)


PINS = ("00", "00", "01", "11", "10")
PACKET = {"00": 3, "10": 4, "01": 2, "11": 0}
STORED = {"00": 1, "10": 4, "01": 2, "11": 3}


def changed(word, mask):
    return f"{int(word, 2) ^ int(mask, 2):02b}"


class RadixRegisterTest(unittest.TestCase):
    def check_labels(self, trace):
        self.assertEqual(trace.labels, tuple((r.tick+6069, r.station) for r in trace.records))

    def test_full_serial_acceptance(self):
        for q, mask in product(range(5), PAIRS):
            with self.subTest(q=q, mask=mask):
                trace = replay((HOLD, HOLD), q, masks=(mask, "00"))
                first, second = trace.records
                value = changed(PINS[q], mask)
                self.assertEqual((first.pending, first.before), (PINS[q], PINS[q]))
                self.assertEqual(first.entered, value)
                self.assertEqual(first.packet, PACKET[value])
                self.assertEqual(first.station, STORED[value])
                self.assertEqual((second.pending, second.before, second.entered), (value,)*3)
                self.assertEqual(second.station, STORED[value])
                self.check_labels(trace)

    def test_repeated_changes(self):
        keys = (KEEP, SWAP, PARITY, COPY, SWAP, HOLD)
        masks = ("01", "11", "01", "10", "11", "00")
        trace = replay(keys, 3, masks=masks)
        before = "11"
        for key, mask, r in zip(keys, masks, trace.records):
            self.assertEqual((r.before, r.pending), (before, before))
            a, b = changed(before, mask)
            self.assertEqual((r.entered, r.packet), (a+b, PACKET[a+b]))
            before = {KEEP: a+b, SWAP: b+a, PARITY: b+str(int(a != b)),
                      COPY: b+b, HOLD: a+b}[key]
            self.assertEqual(PINS[r.station], before)
        self.check_labels(trace)

    def test_tag_rules(self):
        for rule, word in product(PHASE, repeat=2):
            trace = delayed((rule,), word, 1)
            queue = word[1:] + (rule if word.startswith("1") else "")
            self.assertEqual(trace.records[0].station, PHASE[queue])
            self.check_labels(trace)

    def test_delayed_detection(self):
        plan = ("01", "")
        base = delayed(plan, "1", 4, 2)
        self.assertEqual(base.zero, ())
        self.check_labels(base)
        for mask, first in (("10", 2), ("01", 1), ("11", 1)):
            trace = delayed(plan, "1", 4, 2, edit=(1, mask))
            self.assertEqual(trace.records[:3], base.records[:3])
            self.assertEqual(trace.records[3].pending, "01")
            self.assertEqual([r.entered for r in trace.records[3:6]],
                             [changed("01", mask)]*3)
            self.assertEqual(trace.zero, tuple((3*i+2)*PERIOD+6069 for i in range(first, 4)))
            self.check_labels(trace)

    def test_second_occurrence(self):
        trace = delayed(("01", ""), "1", 5, 1, edit=(3, "01"))
        self.assertEqual(trace.zero, (7*PERIOD+6069, 9*PERIOD+6069))
        self.check_labels(trace)

    def test_input_checks(self):
        for keys, q, masks in (((), 0, ()), ((COPY,), 5, ("00",)),
                               ((COPY,), 0, ("x0",)), (((1, 2, 9),), 1, ("01",))):
            with self.assertRaises(ValueError):
                replay(keys, q, masks=masks)
        with self.assertRaises(ValueError):
            delayed(("00",), "1", 1)


if __name__ == "__main__":
    unittest.main()
