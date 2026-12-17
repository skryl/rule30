from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import PROGRAM, miniature
from research.double_relay_bobbin_track.post_reader.double_relay_bobbin_track_post_reader import (
    Contact, Job, key, pack, parse, recover, split, trial, visit,
)


class ReaderTests(TestCase):
    def test_schedule(self):
        for ops in ((), (10, 0, 2), (3, 54, 1), (1, 2, 600, 5, 1, 0)):
            for pc, x, y in product((0, 1, 13), repeat=3):
                job = Job(ops, pc, x, y)
                self.assertGreater(pack(job), 0)
                for k in (0, 1, 7, 200):
                    stage = trial(job, k)
                    self.assertGreater(stage, k)
                    self.assertEqual(visit(stage), job)
                    self.assertEqual(stage*2, trial(job, k+1))
        self.assertEqual(visit(0), Job((), 0, 0, 0))
        self.assertEqual([trial(Job((), 0, 0, 0), k) for k in range(4)], [15, 30, 60, 120])

    def test_packing(self):
        self.assertEqual(split(0), (0, 0))
        for n in range(1, 500):
            self.assertEqual(key(*split(n)), n)
        for args in ((0, -1), (-1, 0)):
            with self.assertRaises(ValueError):
                key(*args)
        with self.assertRaises(ValueError):
            visit(-1)

    def test_moving_appointments(self):
        # With P=4 the tiny rank-zero test violates the geometric bound.
        for word in ("01", "11"):
            records = miniature(word)
            for (_, queue), record in list(zip(PROGRAM.states(word, 3), records))[1:]:
                receipt = record.tick+64360*(record.site-164)
                got = recover(3+3*record.rank, receipt)
                self.assertEqual(got, Contact(record.tick, record.site, queue))
                self.assertEqual(int(got.queue[0]), record.raw)

    def test_exact_decoder(self):
        for length in range(1, 8):
            for chars in product("01", repeat=length):
                word = "".join(chars)
                for count in (70, 105):
                    for exponent in (7, 8, 9, 10, 11, 12, 31, 32, 128, 401):
                        quantum = 1 << exponent
                        for gap in (127, quantum, 2*quantum+3, 3*quantum, 4*quantum):
                            tick = quantum*(body(word)//2+2+count+70*(gap-126))
                            hops = tick-gap
                            self.assertEqual(recover(exponent, tick+64360*hops),
                                             Contact(tick, 164+hops, word))

    def test_invalid(self):
        for value in (0, 2, 72, 82):
            with self.assertRaises(ValueError):
                parse(value)
        for args in ((-1, 10), (7, 0), (8, 3), (9, 49353945777)):
            with self.assertRaises(ValueError):
                recover(*args)
