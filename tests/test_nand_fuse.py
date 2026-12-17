import itertools
import unittest

from research.general.nand_fuse.nand_fuse import replay, update, write


def words(n):
    return ["".join(bits) for bits in itertools.product("01", repeat=n)]


class FuseTests(unittest.TestCase):
    def test_nand(self):
        for initial in (0, 1):
            for z, y in itertools.product((0, 1), repeat=2):
                steps = list(replay("nand", [f"{z}{y}", "11"], initial=initial))
                a, b = steps
                self.assertEqual(a.writes, f"{z ^ initial}{initial}{y}")
                self.assertEqual(a.middle, update(a.writes))
                self.assertEqual(a.target, z ^ (initial & y))
                self.assertEqual(a.outgoing, b.incoming)
                self.assertEqual(b.writes[1], str(1 - (initial & y)))

    def test_nand_source_and_trials(self):
        for x, command, bit in itertools.product((0, 1), words(2), (0, 1)):
            for v, u in itertools.product(words(3), repeat=2):
                a, b = replay("nand", [command, "01"], initial=x,
                              selectors={0: bit}, first={0: v}, second={0: u})
                self.assertEqual(a.middle, update(v))
                self.assertEqual(a.outgoing, 1 - (bit & int(command[1])))
                self.assertEqual(b.incoming, a.outgoing)
                self.assertEqual(b.writes, f"{b.incoming}{b.incoming}1")

    def test_to_all_eight_from_preloads(self):
        old = words(3)
        result = list(replay("triples", old))
        self.assertEqual([r.old for r in result], old)
        self.assertEqual({r.writes for r in result}, set(old))
        for step in result:
            self.assertEqual(step.writes, write(step.old))
            self.assertNotEqual(step.writes[1], step.old[1])
            self.assertNotEqual(step.writes[2], step.old[2])
            p, q, r = map(int, step.writes)
            self.assertEqual(step.target, p ^ (q & r))

    def test_every_triple_edit(self):
        for data, v, u in itertools.product(words(3), repeat=3):
            a, b = replay("triples", [data, "111"], first={0: v}, second={0: u})
            self.assertEqual(a.middle, update(v))
            self.assertEqual(a.enable, int(v[1:] != "11"))
            p, q, r = map(int, u)
            self.assertEqual(a.target, p ^ (a.enable & (q | r)))
            self.assertEqual(b.old, "111")

    def test_enable_is_computed(self):
        off = next(replay("triples", ["010"], first={0: "011"}, second={0: "001"}))
        on = next(replay("triples", ["010"], first={0: "010"}, second={0: "001"}))
        self.assertEqual((off.enable, on.enable), (0, 1))
        self.assertEqual((off.target, on.target), (0, 1))

    def test_first_result_cnot(self):
        for p, q in itertools.product((0, 1), repeat=2):
            a = next(replay("triples", ["010"], first={0: f"{p}{q}1"}))
            self.assertEqual(a.target, p ^ q)

    def test_invalid(self):
        calls = [
            (("triples", ["10"]), {}),
            (("triples", ["010"]), {"selectors": {0: 1}}),
            (("nand", ["00"]), {"first": {1: "001"}}),
            (("nand", ["00"]), {"second": {0: "201"}}),
        ]
        for args, kwargs in calls:
            with self.assertRaises(ValueError):
                list(replay(*args, **kwargs))


if __name__ == "__main__":
    unittest.main()
