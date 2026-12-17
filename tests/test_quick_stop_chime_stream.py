import unittest

from research.quick_stop.chime.quick_stop_chime import encode as original
from research.quick_stop.chime_stream.quick_stop_chime_stream import decode, encode, launches, replay, tape


class StreamTests(unittest.TestCase):
    def test_layout(self):
        for b in range(2):
            self.assertEqual(original(f"0{b}"), encode(b, ""))
            for data in ("", "0", "1", "1101", "01"*100):
                self.assertEqual(decode(encode(b, data)), (b, data))
        self.assertEqual(tape(1, "1"), "01000100")
        for data in ("", "10101"):
            x, y = encode(0, data), encode(1, data)
            self.assertEqual([i for i in range(-5, 4200) if x[i] != y[i]], [71])
        x, y = encode(0, "101"), encode(0, "111")
        self.assertEqual([i for i in range(-5, 4200) if x[i] != y[i]], [4102])

    def test_duration(self):
        self.assertEqual(replay(1).completion, 106)
        self.assertEqual(replay(1, "1").completion, 6154)
        self.assertEqual(replay(0, "1").completion, 18)
        for data in ("", "0", "110", "011"*35):
            self.assertEqual(replay(1, data).stop, 692)
            self.assertEqual(replay(1, data, veto=True).quiet_from, 693)
            self.assertEqual(replay(0, data).quiet_from, 440)

    def test_repeated_writes(self):
        for data in ("1", "010", "10101"):
            path = launches(0, data, 180)
            self.assertEqual(len(path), 181)
            self.assertTrue(all("11" not in v for _, _, v in path))
            self.assertGreater(sum(phase == 2 and v.startswith("1")
                                   for _, phase, v in path), 45)
            for (t, phase, v), (u, _, w) in zip(path, path[1:]):
                self.assertGreater(u, t)
                self.assertEqual(w, v[1:]+("100" if phase == 2 and v[0] == "1" else ""))
