from itertools import product
from unittest import TestCase

from research.compass.seal_scan import compass_seal_scan as reader
from research.compass.sentinel import compass_sentinel as sentinel
from research.compass_bell.overview.compass_bell import Target
from research.compass.seal.compass_seal import replay, serial
from research.general.rule30.rule30 import Program, words


def decoded(p, e):
    try:
        return "".join(reader.history(p, e)), "".join(reader.tape(p, e))
    except reader.Invalid:
        return None


class TestSealScan(TestCase):
    def test_residue(self):
        for n in [*range(4096), 2**137+1, 5**871, 3**3011]:
            self.assertEqual(reader.total(n), n % 13)

    def test_fixed_table_and_grammar(self):
        for m in (1, 2, 3, 4, 9):
            for k in range(m):
                p = Target(Program(("101",)*m), k)
                for u, v in product(words(3), repeat=2):
                    e = serial(p, u, v)
                    self.assertEqual(decoded(p, e), (u, v))
                    if not u:
                        self.assertEqual("".join(reader.original(p, e)), v)
                    else:
                        with self.assertRaises(reader.Invalid):
                            list(reader.original(p, e))

    def test_irregular_indices(self):
        p = Target(Program(("1", "010")), 1)
        for n in range(-5, 4000):
            self.assertIsNone(decoded(p, n))
        for u, v in (("1", ""), ("011", "10"), ("10"*26, "11"*10)):
            e = serial(p, u, v)
            for i in range(e.bit_length()+1):
                z = e ^ (1 << i)
                result = decoded(p, z)
                if result is not None:
                    self.assertEqual(serial(p, *result), z)

    def test_stream_comparison(self):
        p = Target(Program(("11", "1")), 0)
        q = sentinel.target(p)
        for word in words(1):
            z = sentinel.load(p, word)
            s = serial(q, "", z)
            for u, v in product(words(3), words(5)):
                e = serial(q, u, v)
                self.assertEqual(reader.check(q, s, e), sentinel.compare(q, z, u, v))

    def test_reduced_rows(self):
        p = Target(Program(("1", "", "", "")), 1)
        q = sentinel.target(p)
        z = sentinel.load(p, "1")
        s = serial(q, "", z)
        t = 3349817324370788507912580200773431674521024752882942598236554345445289889
        ticks = [0, 1, 2, 97, t-32, t-1, t, t+1, t+32]
        _, rows = replay(q, z, ticks)
        self.assertEqual([reader.alarm(q, x) for x in rows], [i == t for i in ticks])
        self.assertEqual([reader.accept(q, x) for x in rows], [i in (1, t) for i in ticks])
        self.assertEqual(s, (4-rows[0].left-rows[0].right)//64)
        for word in ("", "10", "111"):
            z = sentinel.load(p, word)
            s = serial(q, "", z)
            u = ""
            for k, v in q.program.states(z, 33):
                e = serial(q, u, v)
                self.assertTrue(reader.check(q, s, e))
                self.assertFalse(reader.check(q, s, e+1))
                u += v[0]
