import unittest

from research.compass_queue.flare_reel_twin_press.compass_queue_flare_reel_twin_press import observe, replay, install


class TwinPressTests(unittest.TestCase):
    def test_same_write(self):
        for bits in ("01", "10", "11"):
            for k in (0, 3, 140):
                x = replay(bits, k)
                self.assertEqual(x.vertical, None if bits == "11" else 39+22*k)
                self.assertEqual(x.contacts[9+2*k].tick, 18+22*k)
                self.assertEqual(x.contacts[9+2*k].tape, "001" if bits == "11" else "0")

    def test_two_presses(self):
        for k, m in ((0, 0), (2, 7), (431, 53)):
            x = replay("11", k, m, presses=2)
            self.assertEqual(x.vertical, 61+22*(m+k))

    def test_direct_assignment(self):
        for w in ("01", "10", "11"):
            row = install(w)
            t = 18+22*4
            _, rows = observe(row, [t], t+22, "auto")
            raw = [row[i] for i in range(-150, 175)]
            for j, r in enumerate(rows):
                if j == t:
                    raw[159], raw[163] = 0, 1
                self.assertEqual(r, "".join(map(str, raw[151:172])))
                raw = [0]+[a ^ (b | c) for a, b, c in zip(raw, raw[1:], raw[2:])]+[0]

    def test_no_press(self):
        for w in ("00", "01", "10", "11"):
            x = replay(w, presses=0)
            self.assertEqual(x.vertical, 17 if w == "00" else None)
