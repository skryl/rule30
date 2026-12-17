"""An equal-time Flare family with both payload values and late starts."""
from ast import literal_eval
from pathlib import Path
import unittest

from research.double_relay_bobbin_track.post_flash_twin.double_relay_bobbin_track_post_flash_twin import (
    FIRST, MOUTH, START, alignment, bridge, build, check, fronts, launch,
    site, update, walk,
)
from research.flare.first.flare_first import packed as bits
from research.flare.inverter.flare_inverter import past
from research.general.orbits.orbits import sample
from research.penta.bridge.penta_bridge import TICK, packed


class TestTwin(unittest.TestCase):
    def test_guard(self):
        root = Path(__file__).resolve().parents[3]
        proof = (root / "Rule30/DoubleRelayBobbinTrackPostFlashTwin.lean").read_text()
        data = proof.split("(if b then ")[1].split(").getD t")[0]
        high, low = map(literal_eval, data.split("  else "))
        self.assertEqual(fronts(0), low)
        self.assertEqual(fronts(1), high)

    def test_timing(self):
        self.assertEqual(MOUTH, 21 + 13 * alignment(TICK))
        self.assertEqual(FIRST, TICK + 27 + 26 * alignment(TICK))
        for t in range(135):
            n = alignment(t)
            self.assertEqual(n % 2, 0)
            self.assertGreaterEqual(9 + 13 * n, 32 * t + 13)
            self.assertEqual((13 * n + 39 * t) % 143, 0)
            for h in (0, 1, 10):
                self.assertEqual(site(25 * t + h), 2 - 13 * t)
        for p in (0, 1):
            for old in (0, 1):
                for pair in ("00", "01", "10", "11"):
                    for b in (0, 1):
                        self.assertEqual(update(p, old, *map(int, pair), b),
                                         (1 - p, b ^ p if pair == "00" else old))

    def test_independent_suffix(self):
        for b in (0, 1):
            for right in ("0", "1", "110010101"):
                x = launch(b, right)
                windows = sorted((t, 2 - 13 * j, 1)
                                 for j in range(7) for t in range(38 + 26 * j))
                _, raw = sample(x, windows)
                at = dict(zip(windows, raw, strict=True))
                for j in range(7):
                    trace = "".join(at[t, 2 - 13 * j, 1] for t in range(38 + 26 * j))
                    self.assertEqual(trace.index("00"), 27 + 26 * j)
                    self.assertEqual(int(trace[-1]), b ^ j % 2)
                for cut in (0, 140):
                    r = walk(x, cut, 157, 300, initial=1 - b)
                    self.assertEqual(r.writes[-1], (r.wake - 27, b))
                    self.assertEqual(r.result, b)

    def test_dock(self):
        for t in (0, 1, 11, 50):
            for z in (0, 1, 0x5348, 0x97BDA0):
                n = alignment(t)
                x = build(z, t)
                _, (raw, answer) = sample(x, [(t, 9 + 13 * n, 13),
                                              (t + 37 + 26 * n, 2, 1)])
                self.assertEqual(raw[:12], bits(376, 12))
                self.assertEqual(raw[-1], answer)

    def test_bridge(self):
        self.assertEqual(past(packed("10"), TICK), past(packed("01"), TICK))
        for w in ("10", "01"):
            x = bridge(w)
            self.assertEqual(x, build(packed(w), TICK))
            self.assertEqual(x.start + len(x.data), START + 29)
            for change in (False, True):
                _, (head, aperture), _ = check(w, change)
                self.assertEqual(head, w[1])
                self.assertEqual(aperture, bits(376, 12) + str(int(head) ^ change))


if __name__ == "__main__":
    unittest.main()
