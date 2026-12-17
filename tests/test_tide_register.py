import unittest

from research.general.orbits.orbits import sample
from research.general.tide_register.tide_register import PORT, REQUEST, check_trace, decode, expanded, fronts, replay, signal, step_set
from research.general.tide_watch.tide_watch import TONE, board


class TideRegister(unittest.TestCase):
    def test_gate(self):
        results = list(replay())
        self.assertEqual(len(results), 16)
        self.assertEqual(sum(t is None for *_, t in results), 9)
        for _, prior, probe, date in results:
            self.assertEqual(date is not None, bool(probe and "1" in prior))

    def test_invariant(self):
        bands = expanded()
        self.assertEqual(sum(map(len, bands)), 2104)
        for r, band in enumerate(bands):
            self.assertEqual({x & 1 for x in band}, {int(TONE[r])})
            self.assertEqual(len({x % 2**27 for x in band}), 1)
            self.assertLessEqual(step_set(r, band, 36), bands[(r+1) % 22])
        self.assertTrue(all(x >> 27 & 1 for x in step_set(17, bands[17], 36)))
        self.assertEqual({x ^ 2**27 for x in bands[18]}, bands[18])
        for x in bands[18]:
            for y in step_set(18, {x}, 36):
                raw = f"{y >> 27 & 63:06b}"[::-1]
                self.assertEqual(decode(raw), x >> 27 & 1)

    def test_message(self):
        trail = list(fronts())
        self.assertEqual(len(trail), 102)
        self.assertEqual(sum(len(s) for w, s in trail), 252)
        self.assertEqual(trail[0], (34, {0x2a24e6dc8}))
        for j, ((w, s), (v, t)) in enumerate(zip(trail, trail[1:])):
            self.assertLessEqual(v, w)
            self.assertEqual(t, {z % 2**v for z in step_set(11+j, s, w)})
        _, t, raw, change = signal(19)
        self.assertEqual((t, raw, change), (803, "1010101", [(803, PORT)]))
        self.assertEqual(raw[1:], REQUEST[1:])

    def test_late_message(self):
        data = "101010100001110001111000101"
        times = [392+22*i for i in range(len(data))]
        flips = [(t, PORT) for t, v in zip(times, data) if v == "0"]
        flips.extend((t+1, 42) for t in times)
        _, raw = sample(board(1), [(t+1, PORT, 6) for t in times], flips=flips)
        self.assertEqual("".join(str(decode(s)) for s in raw), data)
        check_trace(flips, None, "auto", 1120)
        for lap in (0, 1, 6, 12, 33):
            _, t, raw, changes = signal(lap, flips)
            self.assertEqual(t, 385+22*lap)
            self.assertTrue(all(t0 == t and 33 <= i <= 39 for t0, i in changes))


if __name__ == "__main__":
    unittest.main()
