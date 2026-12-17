"""The same lower continuation works for every control and measured bit."""
import unittest
from itertools import product

from research.double_tape.station.double_tape_station import TEST
from research.double_tape.three_sync.double_tape_three_sync import CYCLE
from research.double_tape.trit.double_tape_trit import code, guarded, joint, observe, packet, step


class ConditionalTrit(unittest.TestCase):
    def check_clock(self, source, result, start):
        expected = [start]
        for f in source.program:
            expected.append(f[expected[-1]])
        self.assertEqual(result.states, tuple(expected))
        self.assertEqual(result.hits, tuple((source.date+CYCLE*i, z)
                                            for i, z in enumerate(expected)))

    def test_packet_sites(self):
        first = packet(0, 0, ())
        for p, pc in product(range(2), range(3)):
            x = packet(p, pc, ())
            changed = {i-len(x) for i, (a, b) in enumerate(zip(first, x)) if a != b}
            self.assertEqual(changed, ({-1} if p else set()) |
                             ({1: {-8}, 2: {-7}}.get(pc, set())))
        self.assertEqual(step(1, step(0, 0, 1), 1), 2)
        self.assertEqual(step(0, step(1, 0, 1), 1), 1)

    def test_all_states_and_guards(self):
        for p, pc, q in product(range(2), range(3), range(2)):
            x = guarded(q, p, pc, tail="1010011"*30)
            r = observe(x)
            self.assertEqual(r.guard, (q, 1))
            self.assertEqual(r.pins, (int(pc != 1), int(pc != 2), p, q))
            self.check_clock(x, r, step(p, pc, q))

    def test_live_opcode_and_register(self):
        x = guarded(1, 0, 0, [(1, 2, 0), (2, 1, 0)], backend="python")
        self.check_clock(x, observe(x), 1)
        for j, expected in ((-1, 0), (-8, 2), (-7, 0)):
            self.check_clock(x, observe(x, flip=(x.instruction, j)), expected)
        self.check_clock(x, observe(x, flip=(0, 664)), 0)

    def test_actual_borrow_chain(self):
        for a, n in ((0, 0), (0, 1), (64, 0)):
            x = joint(a, n, 1, 1, [(1, 0, 2)], k=3, short=True)
            for edit in (False, True):
                r = observe(x, flip=(TEST, x.wire) if edit else None)
                enable = int(a == 0 and ((n == 0) ^ edit))
                self.assertEqual(r.wire, int(n == 0))
                self.assertEqual(r.guard, (enable, 1))
                self.assertEqual(r.pins, (0, 1, 1, enable))
                self.check_clock(x, r, 2 if enable else 1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            code(1, 3)
        with self.assertRaises(ValueError):
            joint(4, 2, 1, 1, k=0)
        with self.assertRaises(ValueError):
            guarded(2, 0, 0)


if __name__ == "__main__":
    unittest.main()
