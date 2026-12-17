"""Compare record and moving-pair observers and replay their sampled cells."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.duet import forward_duet as duet
from research.forward.duet import forward_tandem as tandem
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, Row


class ForwardDuet(unittest.TestCase):
    def read(self, rules, word, bound):
        p = Program(rules)
        args = (encode(p, word), len(rules), len(header(p)), bound)
        a = tandem.observe(*args)
        b = duet.observe(*args)
        tandem.validate(p, word, a)
        tandem.validate(p, word, b)
        self.assertEqual(a.events, b.events)
        for earlier, pair in ((a.main, b.main), (a.rear, b.rear)):
            self.assertEqual(earlier.records, pair.records)
            times = [t for t, _, _ in pair.samples]
            self.assertEqual(times, sorted(times))
            r = -2
            for record, contact in zip(pair.records, pair.contacts, strict=True):
                self.assertEqual(contact.start, record.start)
                self.assertEqual(contact.arrival, record.start+(-2-r)//2)
                self.assertEqual(contact.hit, record.start+(-2-record.ray)//2)
                self.assertLess(contact.hit, record.end)
                self.assertEqual(contact.ray-contact.selected, record.ray)
                old = r+contact.arrival
                new = contact.ray+contact.hit
                self.assertEqual(old-new, contact.hit-contact.arrival)
                r = contact.ray
        return a, b

    def test_successive_writes(self):
        _, t = self.read(("1", "0"), "1", 4)
        self.assertEqual([r.residue for r in t.main.records], [1, 1, 2, 1, 2, 4])
        self.assertEqual([r.rate for r in t.rear.records], [0, 0, 0, 3, 0, 0, 2, 0, 0])
        self.assertEqual([e.value for e in t.events], [1, 1, 0, None])
        self.assertEqual([e.seen for e in t.events], [2304, 30976, 260352, 1046784])
        self.assertEqual([e.reports(1) for e in t.events], [False, True, False, False])
        self.assertEqual([e.reports(None) for e in t.events], [False, False, False, True])
        self.assertEqual((len(t.main.samples), len(t.rear.samples)), (3888, 4236))

    def test_empty_appendant_mark(self):
        _, t = self.read(("1", ""), "1", 3)
        self.assertTrue(t.events[1].reports(1))
        self.assertEqual(t.events[1].next_main, t.events[1].seen)
        self.assertEqual(t.events[2].next_main, t.events[2].next_rear)

    def test_no_guess_at_zero(self):
        for word in ("", "0", "1", "10", "01", "11"):
            _, t = self.read(("",), word, 5)
            self.assertEqual([e.value for e in t.events], [int(b) for b in word]+[None])
            self.assertEqual(len({e.next_rear for e in t.events}), 1)
            self.assertEqual(t.main.tick, t.rear.tick)

    def test_multibit_output(self):
        _, t = self.read(("10",), "1", 1)
        self.assertEqual([r.rate for r in t.rear.records[-6:]], [3, 0, 0, 2, 0, 0])

    def test_suffix_test(self):
        for d in range(8):
            for padding in (0, 17):
                self.assertTrue(duet.narrow("0"*padding+"1"+"0"*(d+2)+"1"+"0"*padding, d))
                self.assertFalse(duet.narrow("0"*padding+"1"+"0"*(d+3)+"1"+"0"*padding, d))
        with self.assertRaises(ValueError):
            duet.observe(Row(""), 0, 1, 2)
        with self.assertRaises(ValueError):
            tandem.unpack("1")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the native cross-check")
    def test_unmodified_orbit(self):
        p = Program(("1", ""))
        for t in self.read(p.rules, "1", 3):
            tandem.verify(p, "1", t)
