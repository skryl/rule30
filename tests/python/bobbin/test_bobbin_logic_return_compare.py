import unittest

from research.bobbin.logic_return.bobbin_logic_return_compare import (
    decision, extra, guard, install, packet, replay,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    State, generations, scan, send,
)
from research.general.rule30.rule30 import words


class CompareTests(unittest.TestCase):
    def test_guard(self):
        for p in range(5):
            for d in range(5):
                self.assertEqual(send(p, map(int, packet(p, d))), State(p, (d,)))
        for program in words(5):
            row = send(2, [2, 2]+list(map(int, guard(program))))
            self.assertEqual(send(*row), scan(0, program))

    def test_short_operands(self):
        for x in words(2):
            for y in words(2):
                result = replay(x, y, '101101')
                self.assertEqual(result.outcome,
                                 'cycle' if x < y else 'grow' if x > y else 'launch')
                self.assertEqual(result.extra_bits, 6**(2*len(y)+1)*5*len(guard('101101')))

    def test_actual_literal_inputs(self):
        for program in ('', '1', '0000', '101101'):
            raw, base = install('', '')
            program_node = extra(raw, 0, program)
            tape = raw.bits(raw.join(base, program_node))
            self.assertTrue(tape.startswith(raw.bits(base)))
            check = decision('', '')+1
            big = list(generations(tape, check+2))[check:]
            small = list(generations(program, 3))[1:]
            self.assertEqual([(t % 5, row) for t, row, _ in big],
                             [(t % 5, row) for t, row, _ in small])

    def test_common_suffix(self):
        outputs = [replay(x, '0101', '101101') for x in ('0100', '0101', '0110')]
        self.assertEqual([item.outcome for item in outputs], ['cycle', 'launch', 'grow'])
        self.assertEqual([item.extra_bits for item in outputs], [7860602880]*3)
        self.assertEqual(outputs[1].program_line, '1000001000010000')

    def test_long_operands(self):
        result = replay('01'*12, '01'*12, '101101')
        self.assertEqual(result.sweeps, 101)
        self.assertEqual(result.phase, 1)
        self.assertGreater(result.initial_bits, 10**41)

    def test_invalid(self):
        for data in [('a', '', ''), ('', 'c', ''), ('', '', '4')]:
            with self.assertRaises(ValueError):
                replay(*data)


if __name__ == '__main__':
    unittest.main()
