import itertools
import unittest

from research.double_relay.bobbin_universal.double_relay_bobbin_universal import (
    COPY, ENTRIES, ENTRY, INTERPRETER, PROGRAM, STAGES, STOP,
    Registers, Visit, data, initial, literal, replay, unit_block,
)
from research.two_ray.overview.two_ray import EXAMPLE, State


class Universal(unittest.TestCase):
    def test_layout_and_literal_halt(self):
        self.assertEqual((len(STAGES), len(PROGRAM), ENTRY), (42, 719, 3))
        self.assertEqual(data((("halt",),)), 7)
        path = list(literal())
        self.assertEqual(path[0][-1], State(3, 823543, 0))
        self.assertEqual([v.orders for v, _, _ in path], list(range(27)))
        self.assertEqual(path[-1], (Visit(26, STOP, Registers(7, 0, 0, 0, 3, 0)),
                                    29768009946, State(173, 22235661, 0)))
        self.assertEqual(PROGRAM[path[-1][-1].pc], ("halt",))
        self.assertEqual([v for v, _, _ in path if v.stage == STOP],
                         list(replay((("halt",),), State(0, 0, 0), 1))[1:])

    def test_compiled_blocks_against_raw_unit_steps(self):
        for q, row in enumerate(INTERPRETER):
            for n in range(50):
                slow = unit_block(q, n, fast=False)
                self.assertEqual(unit_block(q, n), slow)
                if row:
                    (target, value), cost = row.execute(n)
                    self.assertEqual(slow, (cost, State(ENTRIES[target], value, 0)))
                else:
                    self.assertEqual(slow, (0, State(ENTRIES[q], n, 0)))

    def test_all_orders_with_zero_and_nonzero_exponents(self):
        for q, row in enumerate(INTERPRETER):
            if row is None:
                continue
            for coords in itertools.product((0, 3), repeat=6):
                reg = Registers(*coords)
                v = Visit(21, q, reg)
                fast = v.jump()
                slow = v
                for _ in range(fast.orders-v.orders):
                    (target, n), _ = INTERPRETER[slow.stage].execute(slow.reg.pack())
                    slow = slow.jump(batch=False)
                    self.assertEqual((slow.stage, slow.reg.pack()), (target, n))
                self.assertEqual(slow, fast)
                self.assertGreater(fast.orders, v.orders)
                self.assertNotEqual(fast.stage, q)

    def test_all_fields_and_branch_targets(self):
        for axis, pc, yes, no in itertools.product("XY", range(3), range(3), range(3)):
            for op in (("inc"+axis, yes), ("dec"+axis, yes, no), ("halt",)):
                table = [("incY", 1), ("decX", 0, 1), ("halt",)]
                table[pc] = op
                for x, y in itertools.product((0, 1, 11), repeat=2):
                    s = State(pc, x, y)
                    first, last = replay(table, s, 1)
                    self.assertEqual(first.read(), s)
                    self.assertEqual(last.reg.p, first.reg.p)
                    self.assertEqual(last.stage == STOP, op == ("halt",))
                    if last.stage == COPY:
                        self.assertEqual(last.read(), s.step(table))
                        self.assertEqual(last.reg, initial(table, s.step(table)))
                    else:
                        self.assertEqual((last.reg.x, last.reg.y), (x, y))
                        with self.assertRaises(ValueError):
                            last.read()

    def test_example_and_unbounded_loop(self):
        s = State(0, 2, 1)
        path = list(replay(EXAMPLE, s, 12))
        self.assertEqual(len(path), 8)
        self.assertEqual(data(EXAMPLE), 1011104040)
        for v in path[:-1]:
            self.assertEqual(v.read(), s)
            s = s.step(EXAMPLE)
        self.assertEqual(path[-1].orders, 28277094617)
        self.assertEqual(path[-1].stage, STOP)
        self.assertEqual(s, State(3, 0, 2))
        # A large encoded table and huge initial counters need no packed integer.
        table = (("incY", 31),)*32
        self.assertGreater(data(table).bit_length(), 1000)
        path = list(replay(table, State(31, 10**50, 10**90), 3))
        self.assertEqual(path[-1].read(), State(31, 10**50, 10**90+3))
        self.assertGreater(path[-1].orders.bit_length(), 1000)

    def test_invalid_inputs(self):
        for table in [(), (("incX", 1),), (("bad",),)]:
            with self.assertRaises(ValueError):
                data(table)
        with self.assertRaises(ValueError):
            initial(EXAMPLE, State(-1, 0, 0))
        with self.assertRaises(ValueError):
            list(replay(EXAMPLE, State(0, 0, 0), -1))


if __name__ == "__main__":
    unittest.main()
