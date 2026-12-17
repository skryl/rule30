from itertools import islice, product
from unittest import TestCase, main
from unittest.mock import patch

from research.compass.tally.compass_tally import Board
from research.penta.keel.penta_keel import (
    MATCH, Orbit, Ticket, alarm, compile_row, decode, encode, replay, scan,
    stamp, step, ticket,
)
from research.general.rule30.rule30 import Program


class Keel(TestCase):
    def test_blind(self):
        dates = []
        for b, w in enumerate(("10", "01")):
            sample = Orbit(compile_row(w))
            with patch.object(Board, "distance", side_effect=AssertionError("tap table")):
                trace = list(islice(scan(MATCH, sample), 68))
            self.assertEqual(len(trace), 68)
            self.assertEqual(trace[0].u, 0)
            self.assertFalse(any(alarm(z.u) for z in trace))
            self.assertEqual([z.sample.ray for z in trace[62:]], [-27]*6)
            event = trace[67]
            self.assertEqual(ticket(event.u), Ticket(25, 5, "0", 3, 3, 0))
            self.assertEqual(event.u % 64, 2)
            self.assertEqual(event.sample.bit, b)
            self.assertEqual(alarm(event.later), not b)
            self.assertEqual(alarm(step(MATCH, event.u, 1-b)), bool(b))
            if not b:
                self.assertEqual(step(MATCH, event.later, 1), event.later)
            dates.append((trace[62].u, event.u))
        self.assertEqual(*dates)

    def test_return(self):
        trace = replay("01", commands=140)
        keys = [v.sample.bit for v in trace if ticket(v.u).n]
        self.assertFalse(alarm(trace[-1].later))
        self.assertEqual(len(keys), 140)
        self.assertEqual(keys[:-32], [1-x for x in keys[32:]])
        self.assertNotEqual(keys[0], keys[1])
        self.assertTrue(all(v.sample.ray == -27 for v in trace[62:]))

    def test_tables(self):
        for table in product(("", "0", "11"), repeat=2):
            for word in ("", "0", "1", "10", "01", "11"):
                replay(word, Program(table), 5)
        for w in ("010", "101"):
            replay(w, Program(("11111", "00", "", "0", "01")), 12)

    def test_codec(self):
        for n in range(256):
            self.assertEqual(encode(decode(n)), n)
            c = Ticket(n, n % 15, decode(n), 3, 3*n, n // 17)
            for u in (0, 1, 2**64 - 1, 2**431):
                v = stamp(u, c)
                self.assertGreater(v, u)
                self.assertEqual(ticket(v), c)
                self.assertEqual(alarm(v), c.done())
                self.assertEqual(v % (2 << c.r), c.phase() % (2 << c.r))


if __name__ == "__main__":
    main()
