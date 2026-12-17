import unittest
from itertools import product

from research.quick_library.seal import quick_library_seal as seal


def exact_words(n):
    return (''.join(x) for x in product('01', repeat=n))


class Seal(unittest.TestCase):
    def test_physical_inputs_and_fixed_tails(self):
        for commands, data in product(exact_words(2), exact_words(4)):
            x = seal.initial(commands, data)
            self.assertEqual((x[13], x[15]), tuple(map(int, commands)))
            self.assertEqual(tuple(x[-k] for k in range(4)), tuple(map(int, data)))
            self.assertTrue(all(x[i] == seal.field(i) for i in range(-42, -3)))
            self.assertTrue(all(x[i] == seal.field(i) for i in range(17, 52)))

    def test_all_six_bits_and_diagnostics(self):
        method, delay = seal.check()
        self.assertTrue(method)
        self.assertEqual(delay, 1)

    def test_same_write_then_different_retention(self):
        for data in exact_words(4):
            for commands in exact_words(2):
                x = tuple(map(int, data))
                y = seal.commit(commands == '01', x)
                self.assertEqual(y[1+x[0]], x[1+x[0]] ^ (commands == '01'))
                self.assertEqual(y[2-x[0]], x[2-x[0]])

    def test_replay(self):
        _, rows = seal.replay(diagnostic=True)
        self.assertEqual([seal.show(row[1]) for row in rows],
                         ['0000', '1101', '0111', '1010'])
        first, second = rows[0][-1], rows[2][-1]
        self.assertEqual(first, ((1, 0, 0), (0, 0, 1)))
        self.assertEqual(second, ((0, 1, 1), (1, 0, 1)))
        self.assertEqual(first[1][2], second[0][2])
        self.assertEqual(rows[-1][3], rows[0][1])

    def test_every_secondary_input(self):
        seen = set()
        for b, c, d in product((0, 1), repeat=3):
            _, rows = seal.replay(data=f'0{b}{c}{d}', rounds=3)
            x, y = rows[0][-1]
            seen.add(x)
            self.assertEqual((x[0], x[1]), (rows[0][2][1], c))
            z, w = rows[2][-1]
            self.assertEqual(z[0], 1-x[0])
            self.assertEqual(y[1+x[0]], z[1+x[0]])
            self.assertEqual(y[1+x[0]], w[1+x[0]])
        self.assertEqual(len(seen), 8)

    def test_one_site_trigger(self):
        for site in seal.SITES:
            for state in exact_words(3):
                x, y = (seal.program(site, live, state) for live in (0, 1))
                self.assertEqual([i for i in range(site.ray-9, 24) if x[i] != y[i]],
                                 [site.trigger])
                lane = sum(x[site.ray-i] << i for i in range(3))
                self.assertEqual(seal.show(seal.verify_site(site)[lane]), state)

    def test_two_sweeps(self):
        for site in seal.SITES:
            _, a = seal.replay_site(site, 1)
            _, b = seal.replay_site(site, 0)
            self.assertEqual(a[0], b[0])
            addr = a[0][1][0]
            self.assertEqual(a[1][1][0], 1-addr)
            self.assertEqual(a[0][-1], a[1][1][1+addr])
            self.assertEqual(a[0][-1], a[1][2][1+addr])
            self.assertEqual(b[0][1], b[1][1])

    def test_invalid(self):
        for action in (lambda: seal.initial('2', '0000'), lambda: seal.replay(rounds=0),
                       lambda: seal.initial('01', '001'), lambda: seal.program(seal.SITES[0], 2),
                       lambda: seal.program(seal.SITES[0], 1, '00')):
            with self.assertRaises(ValueError):
                action()


if __name__ == '__main__':
    unittest.main()
