import unittest

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import contacts, latch, replay
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import words


class LatchTests(unittest.TestCase):
    def test_same_program_one_changed_letter(self):
        m = latch("010")
        self.assertEqual(len(m.program.rules), 8)
        for word, middle, final in (("00100", "010", "00100"), ("00000", "000", "00")):
            self.assertEqual(m.replay(0, word), (1, middle))
            self.assertEqual(m.replay(1, middle), (0, final))
        live = replay("010", "00100", 184)
        self.assertEqual((live.phase, live.tape), (0, encode("00100")))
        self.assertEqual(replay("010", "00100", 184*20).alarms(), ())
        latched = replay("010", "00000", 200)
        self.assertEqual((latched.phase, latched.tape), (0, encode("0")))
        train = replay("010", "00000", 400)
        self.assertEqual(train.alarms(), (210, 220, 260, 300, 340, 380))
        self.assertEqual(train.alarms(lambda j: j >= 280), (300, 340, 380))

    def test_payload_independent_train(self):
        block = "1000000000100000000010000000000000100000"
        for payload in words(3):
            trace = replay(payload, "0", 240)
            self.assertEqual((trace.phase, trace.tape), (0, encode("0")))
            self.assertEqual(trace.bits, block*6)
            self.assertEqual(trace.alarms(), tuple(range(20, 240, 40)))

    def test_window_bound(self):
        trace = replay("1", "0", 160)
        for start in range(40):
            self.assertTrue(trace.alarms(lambda j: start <= j < start+60))
        self.assertFalse(trace.alarms(lambda j: 1 <= j < 60))
        # A single precisely placed suppression per period can block all hits.
        self.assertFalse(trace.alarms(lambda j: j % 40 != 10))
        # Arbitrary erasures outside the three required positions are harmless.
        self.assertEqual(trace.alarms(lambda j: j % 40 in (0, 10, 20)), trace.alarms())

    def test_selector(self):
        for payload in ("", "010", "1101"):
            m = latch(payload)
            for word in words(5):
                if len(word) != 5:
                    continue
                phase, middle = m.replay(0, word)
                self.assertEqual(m.replay(phase, middle),
                                 (0, "0"+(payload if word[2] == "1" else "")+"0"))

    def test_moving_physical_prefix(self):
        for word in ("0", "00000", "00100"):
            for loss in (lambda j: 0, lambda j: j % 3, lambda j: 10**10):
                data = tuple(contacts("010", word, loss=loss))
                self.assertTrue(all(a.tick < b.tick for a, b in zip(data, data[1:])))
                self.assertEqual("".join(t.bit for t in data), replay("010", word, 21).bits)
        self.assertEqual([(t.command, t.tick, t.site)
                          for t in contacts("010", "0", loss=lambda j: j % 3) if t.bit == "1"],
                         [(0, 1, -3), (10, 47099, 47069), (20, 94371835, 94371780)])

    def test_reject_bad_inputs(self):
        for args in (("010", "", 0), ("010", "0", -1), ("bad", "1", 20)):
            with self.assertRaises(ValueError):
                replay(*args)
        with self.assertRaises(ValueError):
            tuple(contacts("1", "1", 22))
        with self.assertRaises(ValueError):
            tuple(contacts("1", "1", loss=lambda j: -1))


if __name__ == "__main__":
    unittest.main()
