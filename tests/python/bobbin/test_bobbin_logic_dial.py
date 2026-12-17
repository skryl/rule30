import unittest
from itertools import product

from research.bobbin.logic_dial.bobbin_logic_dial import (
    Binary, EARLY, EXAMPLE, ISOLATE, LATE, MARKED, SHIFT, arithmetic, key, run,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import step


class DialTests(unittest.TestCase):
    def test_binary_dag_matches_direct_sweeps(self):
        for n in range(6):
            for letters in product("01", repeat=n):
                for t in range(5):
                    raw = Binary()
                    bits = "".join(letters)
                    root = raw.literal(bits)
                    date = t
                    for _ in range(4):
                        raw, root = raw.sweep(root, date % 5)
                        date, bits = step(date, bits)
                        self.assertEqual(raw.bits(root), bits)
                        self.assertEqual(raw.length[root], len(bits))

    def test_one_hot_filter(self):
        for d in range(5):
            self.assertEqual(drive(ISOLATE, (d,)*25), (ISOLATE, MARKED if d == 4 else ()))
        self.assertEqual(drive(EARLY, MARKED), (LATE, (0,)))
        for trace in (EARLY, LATE):
            self.assertEqual(drive(trace, SHIFT), (trace, (3,)))

    def test_padding(self):
        for suffix, word in [((1, 1), ()), ((4, 1), (2,)), ((1, 4), (3,))]:
            self.assertEqual(drive((3,)*3, (1,)*3 + suffix), ((3,)*3, word))

    def test_all_five_raw_successors(self):
        samples = [run(1, i, 0) for i in range(5)]
        self.assertEqual([s.state for s in samples], list(EXAMPLE[3:] + EXAMPLE[:3]))
        extra = 1500 * sum(len(key(s)) for s in EXAMPLE)
        for i, sample in enumerate(samples):
            self.assertEqual(sample.input_bits, samples[0].input_bits + i*extra)

    def test_live_arithmetic_on_both_branches(self):
        # This is the same binary program with two extra input pulses.
        _, tripled = arithmetic(1, 0, 0)
        divided, _ = arithmetic(1, 0, 2)
        self.assertEqual(tripled.state, State(4, (4,)*25))
        self.assertEqual(divided.state, State(4, (4,)*2))

    def test_invalid_address(self):
        with self.assertRaises(ValueError):
            key(State(5, ()))


if __name__ == "__main__":
    unittest.main()
