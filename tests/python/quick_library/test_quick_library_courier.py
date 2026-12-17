import unittest
from itertools import product

from research.quick_library.courier import quick_library_courier as courier


class Courier(unittest.TestCase):
    def test_literal_sites_and_tails(self):
        for values in product('01', repeat=3):
            x = courier.initial(''.join(values), -1466)
            self.assertEqual(tuple(x[5+k] for k in (2, 3, 8)), tuple(map(int, values)))
            self.assertTrue(all(x[i] == courier.field(i) for i in range(-42, 5)))
            self.assertTrue(all(x[i] == courier.field(i) for i in range(15, 53)))

    def test_trace_programs_and_all_three_record_inputs(self):
        name, count = courier.check()
        self.assertTrue(name)
        self.assertEqual(count, 416)

    def test_first_contact_and_readout(self):
        for i, j, k in product((0, 1), repeat=3):
            p = courier.show((i, j, k))
            for n in (0, 1, 4):
                _, t, q, b, out = courier.watch(p, n)
                self.assertEqual((t, q, b, out), (135+288*n, 1-(i | j), k, k ^ (i | j)))

    def test_same_input_two_records(self):
        _, a, b = courier.pair()
        self.assertEqual((a.ray, b.ray), (-1466, -1492))
        self.assertEqual(a.ticks, (904, 975, 981, 1064))
        self.assertEqual(tuple(t+16 for t in a.ticks), b.ticks)
        self.assertEqual([courier.show(x) for x in a.states], ['000', '100', '000', '001'])
        self.assertEqual([courier.show(x) for x in b.states], ['000', '011', '111', '001'])

    def test_fixed_offsets_and_two_causal_comparisons(self):
        for d in range(13):
            _, a = courier.replay('011', 115, d, '101', True)
            _, b = courier.replay('010', 115, d, '101', True)
            self.assertEqual(a.ticks, b.ticks)
            self.assertEqual(a.states[0], b.states[0])
            self.assertEqual(a.gate[:2], b.gate[:2])
            self.assertTrue(all(x != y for x, y in zip(a.states[1][:2], b.states[1][:2])))
            self.assertEqual(a.states[3][:2], b.states[3][:2])

    def test_command_updates(self):
        for v in product('01', repeat=3):
            p = ''.join(v)
            for k in range(-1, 19):
                q, b = courier.command(p, k)
                self.assertEqual(courier.command(p, k+1), (1-q, b ^ (1-q)))
                a = courier.position(k, q)
                c = courier.position(k+1, 1-q)
                self.assertEqual((c[0]-a[0], c[1]-a[1]), (8, -2 if q else -8))

    def test_independent_python_path(self):
        _, p, q = courier.pair('001', 120, 10, 'python')
        self.assertNotEqual(p.target, q.target)
        _, a = courier.replay('101', 119, 5, '100', True, backend='python')
        _, b = courier.replay('101', 119, 5, '100', True)
        self.assertEqual(a, b)

    def test_reject_invalid(self):
        for action in (lambda: courier.initial('12', -60), lambda: courier.initial('111', 8),
                       lambda: courier.replay(hop=107), lambda: courier.replay(d=13),
                       lambda: courier.replay(raw='0'), lambda: courier.watch('111', -1)):
            with self.assertRaises(ValueError):
                action()


if __name__ == '__main__':
    unittest.main()
