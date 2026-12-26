"""A target write can become the immediate accumulator of the next operation."""
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_relay as relay


AVAILABLE = all((relay.transfer.wave.REPO_ROOT / name).is_file()
                for name in ("preload_fast", "orbit_fast"))


class RelayTests(unittest.TestCase):
    def test_invalid(self):
        for digits in ("", "1012"):
            with self.assertRaises(ValueError):
                list(relay.schedule(0, digits))
        with self.assertRaises(ValueError):
            relay.verify(rounds=0)

    def test_material_distance(self):
        events = list(relay.schedule(3100, "0111"))
        self.assertEqual(len(events), 188)
        for i in range(4):
            first = 3100+27*i
            times = [first+j//2 for j in range(42)]
            slot = events[47*i:47*(i+1)]
            self.assertEqual([t for t, _ in slot], times+[first+21]*5)
            self.assertEqual([v for _, v in slot[42:]], [0, 1, 0, 1, 1])

    def test_shift(self):
        # All possible unrelated bits at D+9 and D+10. Change just the
        # intermediate write, never the control or any other cell.
        for b in (0, 1):
            for w in (0, 1):
                for extra in ("00", "01", "10", "11"):
                    cells = relay.chain.state(f"11010110{b}1{b}{b}0{w}"+extra)
                    first = cells ^ ((cells >> 1) | (cells >> 2))
                    self.assertEqual((first >> 11) & 1, b ^ w)
                    for flip in (0, 1):
                        k = b ^ w ^ flip
                        row = first ^ (flip << 11)
                        for pair in (0, 3, 0, 3, 0):
                            self.assertEqual(row & 3, pair)
                            row ^= (row >> 1) | (row >> 2)
                        self.assertEqual(row & 15, 3+8*k)

    @unittest.skipUnless(AVAILABLE, "make preload_fast orbit_fast")
    def test_replayed(self):
        q = relay.verify("1011", rounds=4)
        self.assertEqual(q.taps, (30, 118))
        self.assertEqual(q.end, 37093)
        self.assertEqual(q.writes, ("1110", "1110", "0001", "1110"))
        self.assertEqual((q.stored, q.interventions), ("1110", 0))


if __name__ == "__main__":
    unittest.main()
