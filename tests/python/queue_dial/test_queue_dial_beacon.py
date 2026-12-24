import unittest

from research.general.rule30.rule30 import Program, words
from research.queue_dial.beacon.queue_dial_beacon import Field, Marker, lap, replay, seed


class Counter:
    def __init__(self):
        self.tick = 0

    def advance(self):
        self.tick += 1


class Beacon(unittest.TestCase):
    def test_distinct_installs(self):
        rows = set()
        for w in words(3):
            row = seed(w)
            self.assertLessEqual(len(row.data), 8**len(w))
            self.assertEqual(row.start+len(row.data)-1, -(8**len(w)//2))
            rows.add(row)
        self.assertEqual(len(rows), 15)

    def test_trigger_without_length(self):
        for w in words(2):
            _, at, log = replay(Program(("",)), w, 3)
            self.assertEqual(at, 8**len(w)//2)
            self.assertEqual([v.head for v in log], [*w, None])
            self.assertEqual(log[0].tick, at+4)

    def test_shifts_are_absolute(self):
        # The patch for 0 is a single one at -4, while the empty
        # patch is a one at zero. A fixed receiver distinguishes them.
        self.assertEqual(seed("0").data, seed("").data)
        field = Field(seed("0"))
        trace = []
        for _ in range(5):
            trace.append(field.read(0))
            field.advance()
        self.assertEqual(trace, [0, 0, 0, 0, 1])

    def test_first_request_at_chase(self):
        # No pause is inserted between launch and the following lap.
        for d in range(1, 25):
            for b in "01":
                counter, old = Counter(), Marker("10")
                for _ in range(d):
                    old.advance()
                old.launch()
                new = Marker("10100" if b == "1" else "10")
                laps = 6 if b == "1" else 4
                for _ in range(laps):
                    lap(counter, old, new)
                self.assertEqual(counter.tick, 2*d*laps)
                new.launch()
                lap(counter, new, Marker("10"))
                self.assertEqual(new.position, 8*d)
                self.assertEqual(counter.tick, 2*d*(laps+8))

    def test_two_generated_bits(self):
        _, at, log = replay(Program(("01", "", "")), "1", 4)
        self.assertEqual(at, 4)
        self.assertEqual([v.head for v in log], ["1", "0", "1", None])
        self.assertEqual(log[-1].pair, (0, 1))
