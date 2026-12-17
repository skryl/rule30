import itertools
import unittest

from research.transit.spool.transit_spool import PROGRAMS, remote, replay, seed


class Spool(unittest.TestCase):
    def test_all_programs(self):
        for word in itertools.product("01", repeat=4):
            for a, b, c in itertools.product(range(2), repeat=3):
                _, samples = replay("".join(word), a, b, c)
                current = b
                for command, sample in zip(word, samples[1:], strict=True):
                    current ^= a & int(command)
                    self.assertEqual(sample, (a, current, c))

    def test_program_independent_of_data(self):
        self.assertEqual(len(set(PROGRAMS)), 16)
        for script in ("1010", "1111"):
            for params in itertools.product(range(2), repeat=3):
                x = seed(script, *params)
                self.assertEqual(x.data[3:], seed(script, 0, 0, 0).data[3:])
                self.assertEqual(tuple(x[j] for j in (-1, -2, -3)), params)

    def test_intermediate_target_edit(self):
        for a in (0, 1):
            _, plain = replay("1110", a, 0, 1)
            for j in range(4):
                _, changed = replay("1110", a, 0, 1, edit=j)
                for i, (x, y) in enumerate(zip(plain, changed, strict=True)):
                    self.assertEqual(y, (x[0], x[1] ^ int(i > j), x[2]))

    def test_remote_delivery(self):
        for d in (1, 2):
            for p, q, b in itertools.product(range(2), repeat=3):
                _, arrival, value = remote(d, b, p, q, tail="01100100")
                self.assertEqual(arrival[1], str(p))
                self.assertEqual(arrival[4], str(q))
                self.assertEqual(value, str(q if b else p))
                _, _, other = remote(d, b, p, q, tail="111", edit=True)
                self.assertEqual(other, str(p if b else q))

    def test_backend(self):
        self.assertEqual(replay("0010", 1, 1, 0, backend="python")[1],
                         replay("0010", 1, 1, 0)[1])
        self.assertEqual(remote(1, 0, 1, 0, backend="python")[1:],
                         remote(1, 0, 1, 0)[1:])

    def test_invalid(self):
        for name in ("1", "00000", "1102"):
            with self.assertRaises(ValueError):
                replay(name, 0, 1)
        with self.assertRaises(ValueError):
            remote(0, 0, 0, 1)
        with self.assertRaises(ValueError):
            remote(1, 2, 0, 1)
