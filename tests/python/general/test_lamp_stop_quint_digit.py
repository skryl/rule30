"""Raw counter reads, lossless adapters and the sampling-order limitation."""
import unittest

from research.general.lamp_stop import quint_digit as digit


class Digit(unittest.TestCase):
    def test_every_entry_exit(self):
        for b in range(2):
            rows = []
            for r in range(5):
                board, ports = digit.install(r, "", b, exit_digit=r)
                rows.append(board.data)
                self.assertEqual(ports, [(400-12*r, 569-12*r), (502, 716)])
                a, z = digit.traces(board, ports, 30, backend="python")[1]
                self.assertEqual(digit.decode(a), (r, b))
                self.assertTrue(z.startswith(("012201212", "012200212")[b]))
            self.assertEqual(len(set(rows)), 1)

    def test_wrap_and_return(self):
        cuts = "++---"
        for b, program in ((1, "+"), (0, "+.")):
            row, probes = digit.install(4, cuts, 0, program=program, exit_digit=3)
            traces = digit.traces(row, probes, 60)[1]
            self.assertEqual([digit.decode(t) for t in traces[:-1]],
                             [(9, b), (10, b), (11, b ^ 1), (10, b ^ 1), (9, b), (8, b)])
            self.assertTrue(traces[-1].startswith(digit.PULSE[::-1]+("012201212", "012200212")[b]))

    def test_order_is_in_sampling(self):
        a, p = digit.install(2, "+-", 1, exit_digit=2)
        b, q = digit.install(2, "-+", 1, exit_digit=2)
        self.assertEqual((a.data, a.start), (b.data, b.start))
        self.assertEqual((p[0], p[2:]), (q[0], q[2:]))
        self.assertNotEqual(p[1], q[1])
        self.assertEqual([digit.decode(t) for t in digit.traces(a, p[:-1])[1]],
                         [(2, 1), (3, 0), (2, 0)])
        self.assertEqual([digit.decode(t) for t in digit.traces(a, q[:-1])[1]],
                         [(2, 1), (1, 1), (2, 0)])

    def test_short_trace_does_not_identify_state(self):
        self.assertIsNone(digit.decode(digit.PULSE[::-1]*30))
        self.assertIsNone(digit.decode("21221"))


if __name__ == "__main__":
    unittest.main()
