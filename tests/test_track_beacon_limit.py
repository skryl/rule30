import unittest

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import words
from research.track.beacon.track_beacon import walk
from research.track.beacon_limit.track_beacon_limit import echo, reports, sparse


class TestLimit(unittest.TestCase):
    def test_final_three(self):
        self.assertEqual(reports("00100", "00000", 250),
                         ([(170, 30), (180, 20), (190, 10)], 200))
        self.assertEqual(reports("00100", "10100", 450), ([], None))

    def test_all_live_steps(self):
        singleton = {2: "1"+"0"*9, 4: "1"+"0"*7, 6: "1"+"0"*9}
        for p in words(3):
            if not p:
                continue
            for w in words(4):
                for phase, tape in track(p).program.states(encode(w), 300):
                    lead = sparse(phase, tape)
                    self.assertEqual(lead is not None, tape == singleton.get(phase))
                    if lead:
                        countdown = list(track(p).program.states(tape, lead, phase))
                        self.assertEqual(len(countdown), lead+1)
                        self.assertEqual(countdown[-1][1], "")

    def test_wrong_reset(self):
        for after in (0, 200000):
            t, last, first, target, replay = echo("00100", "10100", "00000", after)
            self.assertGreater(t, after)
            self.assertEqual(last, 44)
            mask = (2 << last)-1
            self.assertNotEqual(first & mask, target & mask)
            for _ in range(513):
                self.assertEqual(replay & mask, target & mask)
                replay, target = walk(replay, 1), walk(target, 1)


if __name__ == "__main__":
    unittest.main()
