import unittest
from itertools import islice

from research.double_relay_bobbin_track.locator import double_relay_bobbin_track_locator as loc
from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank, start
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program, Row, words


TINY = Program(("",))


class LocatorTests(unittest.TestCase):

    def test_physical_stations(self):
        for word in ("", "0", "1"):
            core, age = start(TINY, word)
            original = Row(core, -age)
            late = loc.record(core, age, 17, 25)
            expected = list(original.cone(0, 1, age+17+25))[-26:]
            self.assertEqual(list(late), [(a, a | b) for a, b in expected])
            shifted = Row(core, -age-len(core)+1)
            centered = list(islice(loc.station(TINY, word), age+30))
            self.assertEqual(centered, [a for a, in shifted.cone(0, 0, age+29)])
            self.assertEqual(centered.index(1), age)

    def test_survey_exhaustive(self):
        for core in ("1", "101", "10011"):
            for advance in range(6):
                for offset in range(8):
                    y = 2*advance+offset
                    for last in range(y+3):
                        data = loc.record(core, advance, offset, last)
                        observed = max(0, loc.triangle(data).bit_length()-1)
                        self.assertEqual(set(loc.choices(core, data)), {
                            (b, observed-2*b) for b in range(observed//2+1)
                            if loc.record(core, b, observed-2*b, last) == data
                        })
                        result = loc.survey(core, data)
                        if last >= y and result is not None:
                            self.assertEqual(result, (advance, offset))
                        if last >= y+2*max(0, 2**y-y):
                            self.assertEqual(result, (advance, offset))

    def test_early_transient(self):
        # Unlabelled short records do not certify their own extent.
        data = loc.record("101", 13, 6, 4)
        self.assertEqual(loc.survey("101", data), (0, 1))
        self.assertEqual(loc.survey("101", loc.record("101", 13, 6, 32)), (13, 6))

    def test_unlabelled_queue(self):
        for word, offset in (("", 73), ("1", 35), ("01", 48)):
            core, age = start(TINY, word)
            data = loc.record(core, age, offset, 2*age+offset)
            self.assertEqual(loc.read(TINY, data), (word, offset))

    def test_intrinsic_arming_and_sharpness(self):
        for word in words(2):
            _, age = start(TINY, word)
            offset = age//3
            times = loc.addresses(TINY, word)
            raw = list(islice(loc.station(TINY, word, offset), age-offset+times[-1]+1))
            origin = raw.index(1)
            self.assertEqual(origin+offset, age)
            received = {i: raw[origin+i] for i in times}
            self.assertTrue(loc.passes(TINY, word, received.__getitem__))
            received[times[-1]] ^= 1
            self.assertFalse(loc.passes(TINY, word, received.__getitem__))
            other = word+"0"
            second = loc.station(TINY, other, start(TINY, other)[1])
            changed = tuple(islice(second, times[-1]+1))
            self.assertEqual(changed[:-1], tuple(raw[origin:-1]))
            self.assertNotEqual(changed[-1], raw[-1])

    def test_moving_marker_arithmetic(self):
        p = latch("010").program
        period = Board(0, header(p)).P
        yes, no = encode("00000"), encode("00100")
        for n in (200, 240, 280):
            tick = period*(launch(3*n, encode("0"))-launch(0, yes))
            self.assertGreater(tick, 0)
            self.assertEqual(rank(tick//period), n)
            self.assertEqual(prior(tick//period), yes)
            self.assertTrue(loc.verify(p, yes, tick))
            self.assertFalse(loc.verify(p, no, tick))
            self.assertFalse(loc.verify(p, yes, tick+1))
            fake = period*(launch(3*n, encode("0"))-launch(0, no))
            self.assertFalse(loc.verify(p, no, fake))


if __name__ == "__main__":
    unittest.main()
