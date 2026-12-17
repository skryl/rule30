import unittest

from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, MARK, START, baseline, replay, starts


class ApexBeatTest(unittest.TestCase):
    def test_reference(self):
        quiet = "".join(str(baseline(t)) for t in range(EVENT+202))
        self.assertEqual(starts(quiet), ())
        self.assertEqual(quiet[662:-101], quiet[763:])
        self.assertEqual(quiet[START:EVENT+1], "0111000")
        pulse = quiet[:EVENT]+"1"+quiet[EVENT+1:]
        self.assertEqual(pulse[START:EVENT+1], MARK)
        self.assertEqual(starts(pulse), (START,))
        for width in range(1, len(MARK)):
            for start in range(EVENT+1-width, EVENT+1):
                self.assertIn(pulse[start:start+width], quiet)

    def test_domain(self):
        with self.assertRaises(ValueError):
            baseline(-1)
        with self.assertRaises(ValueError):
            replay(16)
        with self.assertRaises(ValueError):
            replay(0, end=EVENT-1)

    def test_scalar(self):
        self.assertEqual(replay(5, right="110", backend="python")[1:],
                         ((EVENT,), (START,)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_raw(self):
        for right in ("0", "1", "01100101"):
            for i in range(16):
                self.assertEqual(replay(i, right=right, end=3000)[1:],
                                 ((EVENT,), (START,)) if i == 5 else ((), ()))


if __name__ == "__main__":
    unittest.main()
