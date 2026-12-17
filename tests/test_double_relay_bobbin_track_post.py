import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import schedule
from research.double_relay_bobbin_track.post.double_relay_bobbin_track_post import Appointment, CASES, RULES, mount, replay, track
from research.general.orbits.orbits import EXE, sample


class PostTests(unittest.TestCase):
    def test_short_raw(self):
        # Both physical appointments have the same alignment and controls.
        west = "100011100011010111000"
        for (tape, rank), t, head in zip(CASES, (175, 181), "01"):
            p = schedule(tape, RULES, rank)
            at, row = mount(p, west)
            self.assertEqual(at, Appointment(t, 165))
            self.assertEqual(at.aperture, -p.rank)
            self.assertEqual(at.receive(), t+64360)
            self.assertEqual(at.receive(391), t+73400320)
            points = [(s, j, 1) for s, j, _ in p.prior]
            points.append((t, 161-len(west), len(west)+5))
            _, reads = sample(row, points, "python")
            self.assertEqual(reads[-1], west+"0110"+head)
            self.assertEqual(reads[:-1], [str(b) for _, _, b in p.prior])

    def test_generated_track(self):
        for rank, source in ((8, (0, 0, "0")), (10, (0, 2, "1")),
                             (20, (10, 0, "1")), (34, (20, 6, "1"))):
            before = None
            for slot in (0, 1, 70, 142):
                producer, lo, hi = track("010", "0", rank, slot)
                self.assertEqual(producer, source)
                self.assertEqual(lo.tick, hi.tick)
                self.assertLess(lo.site, hi.site)
                self.assertEqual(hi.aperture, -1)
                self.assertLess(lo.aperture, -1)
                self.assertEqual(hi.receive()-lo.receive(), 64360*(hi.site-lo.site))
                if before is not None:
                    self.assertLess(before.receive(), lo.receive())
                before = hi

    def test_bad_addresses(self):
        with self.assertRaises(ValueError):
            track("010", "0", 7, 0)
        with self.assertRaises(ValueError):
            track("010", "0", 8, 143)
        with self.assertRaises(ValueError):
            Appointment(200, 163).receive()
        with self.assertRaises(ValueError):
            replay("111", 1)
        with self.assertRaises(ValueError):
            replay("000", 6)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_whole_flight(self):
        for args, t, prefix, head, hits in (
                (CASES[0], 65017, "1110", "0", (101198, 169342)),
                (CASES[1], 65023, "00100", "1", (101204, 169348))):
            for flip in (False, True):
                r = replay(*args, flip=flip)
                b = int(head) ^ int(flip)
                self.assertEqual((r.landing, r.earlier, r.launch), (t, prefix, "0110"+head))
                self.assertEqual(r.receipt, "0110"+str(b))
                self.assertEqual(r.hits, hits if b else ())


if __name__ == "__main__":
    unittest.main()
