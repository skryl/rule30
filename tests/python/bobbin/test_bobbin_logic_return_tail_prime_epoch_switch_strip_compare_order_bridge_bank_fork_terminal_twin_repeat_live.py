from itertools import product
import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live as run


class LiveTests(unittest.TestCase):
    def test_all_tick_decoding(self):
        baseline = run.controller(1, 1, backend="python")
        inverted = "".join(str(1-int(bit)) for bit in baseline)
        self.assertEqual(len(baseline), 32*8-2)
        for c, d in product(range(2), repeat=2):
            result = run.controller(c, d, backend="python")
            self.assertEqual(result, baseline if c | d else inverted)

    def test_pins(self):
        wave = run.repeat.inverse(*run.waveform((32, 64, 32)))
        a = run.initial(wave, 0, 0)
        b = run.initial(wave, 1, 1)
        self.assertEqual([i for i in range(a.start, 58288) if a[i] != b[i]], [58284, 58285])

    def test_marker(self):
        self.assertEqual(sum(1 << (j-58258) for j in run.TOGGLES), 0x35FF)
        idle = run.repeat.pulse(".")
        toggle = run.complement()
        self.assertNotEqual(idle[0][0], toggle[0][0])
        self.assertEqual(idle[1][0], toggle[1][0])


if __name__ == "__main__":
    unittest.main()
