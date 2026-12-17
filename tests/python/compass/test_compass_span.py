from unittest import TestCase

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.span.compass_span import before, decode, measure, replay, width
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words


class TestSpan(TestCase):
    def test_edge_with_padding(self):
        for row in (queue.encode(Program(("1",)), "1"), ring.encode("0")):
            for extra in (0, 5, 50):
                self.assertEqual(width(row, -row.start+extra), -row.start-2)
                start = row.start-extra
                padded = Row("0"*extra+row.data, start, row.left, row.right)
                self.assertEqual(width(padded, -start), -row.start-2)
            with self.assertRaises(ValueError):
                width(row, -row.start-1)
        with self.assertRaises(ValueError):
            width(Row("0000", -4), 4)

    def test_readout_many_depths(self):
        p = Program(("0", "011", "", "1011", "10"))
        period = Board(0, queue.header(p)).P
        for w in words(7):
            for i in (0, 1, 2, 3, 12, 171):
                left = 2*period*queue.launch(3*i, w)
                right = 64*ring.launch(i, w)
                self.assertEqual(measure(left, period), (3*i, period << (3*(i+len(w)))))
                self.assertEqual(measure(right, 32), (4*i, 512 << (4*(i+len(w)))))
                for delay in (0, 1, period-1):
                    self.assertEqual(decode("queue", p, left+2*delay), (i % 5, w))
                for delay in (0, 3, 31):
                    self.assertEqual(decode("ring", ring.PILOT, right+2*delay), (i % 3, w))

    def test_post_launch_actual_rows(self):
        p = Program(("1",))
        for kind, program, row, last in (("queue", p, queue.encode(p, "1"), 63),
                                         ("ring", ring.PILOT, ring.encode("1"), 31)):
            for delay in (0, 1, last):
                left = row.start-delay-5
                stop = 150+delay
                _, (got,) = sample(row, [(delay, left, stop-left)])
                moving = Row(got, left-delay)
                span = width(moving, -moving.start)
                self.assertEqual(span, -row.start-2+2*delay)
                self.assertEqual(decode(kind, program, span), (0, "1"))

    def test_predecessor(self):
        p = Program(("", "0", "101", "10000111"))
        for i, rule in enumerate(p.rules):
            for w in words(6):
                self.assertEqual(before(p, i, w+rule), "1"+w)
        with self.assertRaises(ValueError):
            before(p, 2, "1111")

    def test_surviving_zero(self):
        p = Program(("0",))
        _, a = replay("queue", p, "10", steps=6, padding=17)
        self.assertEqual([r.end for r in a], [16448, 17984, 30272, 30272])
        self.assertEqual([r.bit for r in a], ["1", "0", "0", None])
        self.assertEqual([r.alarm for r in a], [True, False, False, False])
        self.assertEqual(decode("queue", p, a[1].width), (0, "00"))

    def test_small_queue(self):
        for w in words(2):
            _, events = replay("queue", Program(("", "")), w, 4, mark=1, backend="python")
            self.assertEqual(len(events), len(w)+1)
            self.assertEqual(any(e.alarm for e in events), w[1:] == "1")

    def test_ring_empty_and_selected(self):
        p = Program(("1", "", ""))
        _, a = replay("ring", p, "", steps=2, padding=2)
        self.assertIsNone(a[0].bit)
        _, b = replay("ring", p, "1")
        self.assertEqual((b[0].popped, b[0].end), (96, 98400))
        self.assertTrue(b[0].alarm)
        _, c = replay("ring", p, "0", steps=2)
        self.assertEqual([(e.bit, e.end) for e in c], [("0", 160), (None, 160)])

    def test_invalid(self):
        p = Program(("",))
        with self.assertRaises(ValueError):
            replay("ring", p, "")
        with self.assertRaises(ValueError):
            replay("queue", p, "", mark=1)
        with self.assertRaises(ValueError):
            measure(65, 32)
