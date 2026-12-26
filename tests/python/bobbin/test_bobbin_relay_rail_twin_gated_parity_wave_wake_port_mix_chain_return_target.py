"""A computed bit controls independent targets on a moving strip."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target as target


AVAILABLE = all((target.transfer.wave.REPO_ROOT / name).is_file()
                for name in ("preload_fast", "orbit_fast"))


class TargetTests(unittest.TestCase):
    def test_bad_input(self):
        for word, loops in (("", 1), ("120", 5), ("0", -1)):
            with self.assertRaises(ValueError):
                target.script(9, 0, word, loops)
        with self.assertRaises(ValueError):
            target.commands(2)
        with self.assertRaises(ValueError):
            target.verify(rounds=0)

    def test_strip(self):
        for control in (0, 1):
            for operand in (0, 1):
                for other in range(32):
                    cells = 3+8*control+16*other
                    for op in target.commands(operand):
                        for q in target.chain.COMMANDS[op]:
                            line = 4*cells+q
                            cells = (line ^ ((line >> 1) | (line >> 2))) & 511
                    expected = f"110{control}1{control}{control}0{operand}"
                    self.assertEqual(cells, target.chain.state(expected))
                    for j in range(13):
                        low, high = (cells >> 3) & 1, cells >> 8
                        self.assertEqual(low+2*high, (control+2*operand+j) % 4)
                        cells = ((cells << 2) ^ ((cells << 1) | cells)) & 511

    def test_schedule(self):
        for phase in range(4):
            for loops in range(6):
                a, ts = target.script(100, phase, "101", loops)
                b, us = target.script(100, phase, "100", loops)
                self.assertEqual(ts, us)
                self.assertEqual(a[:-7-4*loops], b[:-7-4*loops])
                self.assertEqual(ts[-1]+12*loops, 105+3*len(a))
                self.assertEqual((ts[-1]+12*loops) % 4, phase)

    @unittest.skipUnless(AVAILABLE, "make preload_fast orbit_fast")
    def test_orbit(self):
        out = target.verify(rounds=4)
        self.assertEqual(out.taps, (30, 118))
        self.assertEqual(out.times, (37003, 37024, 37045))
        self.assertEqual(out.updates, ("0001", "1110", "0001"))
        self.assertEqual((out.increments, out.terminal, out.stored), (49, 37093, "0001"))


if __name__ == "__main__":
    unittest.main()
