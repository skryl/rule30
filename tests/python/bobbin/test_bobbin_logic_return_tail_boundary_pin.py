from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pin import (
    commands, exception, gate, observe, oracle, prepare, replay,
)


class BoundaryPinTest(TestCase):
    def test_four_modes_and_all_phases(self):
        for mode in range(4):
            for phase in range(5):
                for b in '01':
                    bits = b + '00000' * 2 + '1'
                    r = observe(prepare(bits, mode, phase), len(bits))
                    self.assertEqual(r.head, bits)
                    self.assertEqual(r.gate, oracle(bits, mode, phase))
                    self.assertEqual(r.gate[0] == '0', mode == 0 and b == '1')

    def test_late_pin_flip(self):
        # The command is sampled before its diagnostic flip. Future
        # commands survive unchanged, even when the mode changes.
        bits = '00001' + '00000' * 2 + '000011'
        board = prepare(bits)
        original = observe(board, len(bits))
        for j in (0, 4, 9, 13, 18):
            altered = bits[:j] + str(1-int(bits[j])) + bits[j+1:]
            result = observe(board, len(bits), flips=[j])
            self.assertEqual(result.head, original.head)
            self.assertEqual(result.gate, oracle(altered))
            self.assertEqual(result.gate[:j], original.gate[:j])
        self.assertNotEqual(observe(board, len(bits), flips=[0]).gate, original.gate)

    def test_promise(self):
        # Two phase-1 requests precede the first exceptional
        # request. These indices are zero-based command numbers.
        for n, j in [(3, 204), (4, 260)]:
            bits = ''.join(str(a.bit) for a in commands(n))
            self.assertEqual(exception(oracle(bits)), j)
        self.assertEqual(gate(204), (106761, -53085))

    def test_supplied_stream(self):
        r = replay(1)
        self.assertEqual([j for j, x in enumerate(r.gate) if x == '0'], [1, 51, 92])
        self.assertIsNone(exception(r.gate))

    def test_bad_inputs(self):
        for triple in [('x', 0, 0), ('0', 4, 0), ('1', 3, -1)]:
            with self.assertRaises(ValueError):
                prepare(*triple)
        with self.assertRaises(ValueError):
            observe(prepare('1'), 1, flips=[1])
