from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.post_reader.double_relay_bobbin_track_post_reader import Job, visit
from research.double_relay_bobbin_track.post_reader_chord.double_relay_bobbin_track_post_reader_chord import (
    HOP, INPUTS, PROBES, ROUND, RULES, STATION, align, replay, slot, stage,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program


class ChordTests(TestCase):
    def test_public_slot_and_capacity(self):
        for n in range(32):
            horizon = 101*n
            for fallback in (0, 8):
                j = slot(horizon, n, fallback)
                for size in range(n+fallback+1):
                    offset = n+fallback-size
                    self.assertEqual(horizon+1000+size+offset, j)
        for x in (0, 1):
            job = Job((10, 0, 2), 0, x, 1)
            for size in (0, 13, 327):
                for index in range(12):
                    n = stage(job, size, index)
                    self.assertGreater(n, size+index)
                    self.assertEqual(visit(n), job)

    def test_same_deadline(self):
        for power in (2, 9, 23):
            for rank in (0, 1, 10, 77):
                flights = []
                for i in range(31):
                    tick = (4+i) << (power+3*rank+1)
                    site = tick+164-i
                    t, a = align(power, rank, tick, site)
                    self.assertEqual(a-t, site-tick)
                    self.assertEqual((t-tick) % (4 << (power+3*rank)), 0)
                    self.assertLess(t-tick, 21295*(4 << (power+3*rank)))
                    flights.append(t+HOP*(a-164)+STATION)
                last = ROUND*(max(flights)//ROUND+1)+STATION
                for arrival in flights:
                    self.assertEqual((last-arrival) % ROUND, 0)
                    self.assertGreater(last, arrival)

    def test_rejections(self):
        for args in ((2, 0, 4, 164), (2, -1, 8, 166), (2, 1, 7, 165)):
            with self.assertRaises(ValueError):
                align(*args)
        with self.assertRaises(ValueError):
            slot(-1, 0, 0)
        with self.assertRaises(ValueError):
            stage(Job((), 0, 0, 0), -1, 0)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_two_launch_times(self):
        self.assertEqual(PROBES, (170842, 256022))
        for word in INPUTS:
            head = tuple(Program(RULES).states(word, 3))[-1][1][0]
            for hops in (1, 2):
                record = replay(word, hops)
                self.assertEqual((record.tick, record.site), (20820*hops, 164+hops))
                self.assertEqual(record.history, word)
                self.assertEqual(record.readings, head*2)
                self.assertEqual(replay(word, hops, flip=True).readings, str(1-int(head))*2)
