from itertools import product
import os
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_cascade as cascade

Inst = cascade.Inst
NATIVE = cascade.flag.EXE.is_file() and cascade.flag.PRELOAD.is_file()
LARGE = NATIVE and os.environ.get("RULE30_PRIME_CASCADE") == "1"


class PrimeCascade(TestCase):
    def setUp(self):
        self.program = cascade.tally.compile_terms(())

    def test_passive_words(self):
        for label, gain in ((1, 26), (3, 22)):
            self.assertEqual(cascade.prime.route(cascade.AMPLIFY, label), (4, gain))
        words = ("00100001101011", "0200001101011")
        for bit, word in enumerate(words):
            self.assertEqual(cascade.prime.route(word, 2), (2, 13+bit))
        a, b = cascade.ADD
        self.assertEqual([(i, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y],
                         [(21, "0", "1")])

    def test_schedule(self):
        ops = ((Inst("x", "1211", "0011"),), (Inst("y", "1112", "0011"),))
        points = list(cascade.schedule(self.program, 1, ops))
        self.assertEqual([p.contact() for p in points],
                         [(13798, -7458), (191878, -105768), (1972678, -1094478)])
        for p, q in zip(points, points[1:]):
            self.assertEqual(q.age, 10*p.age+1150+3340*len(p.ops))
            self.assertEqual(q.wall, p.wall+21228+168*p.age+61962*len(p.ops))

    @skipUnless(cascade.flag.PRELOAD.is_file(), "build preload_fast to check projection")
    def test_layout(self):
        ops = [cascade.compare(((), ("x",)), ((), ("y",)))]
        tail = (Inst("z", "1021", "1000"),)
        base = cascade.install(self.program, {"x": 0, "y": 0, "z": 0}, "0", ops, tail)
        p, q = base.points
        self.assertEqual((p.wall, q.wall), (21256, 359608))
        self.assertEqual(len(base.row.data), q.wall+5850)
        self.assertEqual(len(base.row.left), 5850)
        self.assertEqual(base.row.right, "0")
        sites = base.literal(0), p.pin(0), p.pin(1), q.pin(0)
        for bits in product((0, 1), repeat=4):
            b, x, y, z = bits
            board = cascade.install(self.program, {"x": x, "y": y, "z": z}, str(b), ops, tail)
            self.assertEqual(board.points, base.points)
            self.assertEqual(board.row.left, base.row.left)
            self.assertEqual(tuple(board.row[i] for i in sites), bits)
            diff = int(board.row.data, 2) ^ int(base.row.data, 2)
            self.assertEqual(diff, sum(d << -i for d, i in zip(bits, sites)))

    @skipUnless(NATIVE, "build orbit_fast and preload_fast")
    def test_saturation(self):
        for n in range(8):
            bits = "1"*n+"0"*(7-n)
            _, (stage,), _ = cascade.replay(self.program, {}, bits, ())
            self.assertEqual((stage.count, stage.decision), (n, int(n == 0)))
            self.assertEqual(stage.balances, (0, 1, 2, 3) if n else (0, 0, 0, 0))

    @skipUnless(NATIVE, "build orbit_fast and preload_fast")
    def test_selected_count(self):
        ops = [cascade.compare((("x",), ("y",)), ((), ("z",)))]
        values = {"x": 1, "y": 1, "z": 1}
        _, steps, edited = cascade.replay(self.program, values, "1", ops, at=0)
        self.assertEqual(steps, [cascade.Stage(1, 0, 0, (0, -1, 0, 0)),
                                 cascade.Stage(0, 1, 1, (0, 0, 0, 0))])
        self.assertEqual(edited, [cascade.Stage(1, 0, 1, (0, 0, 0, 1)),
                                  cascade.Stage(1, 0, 0, (0, 1, 2, 3))])

    @skipUnless(NATIVE, "build orbit_fast and preload_fast")
    def test_table(self):
        ops = [(Inst("x", "0122", "0110"), Inst("x", "2212", "0011"))]
        tail = (Inst("y", "1211", "0101"),)
        _, steps, edited = cascade.replay(self.program, {"x": 1, "y": 1}, "0", ops, tail, at=0)
        self.assertEqual((steps[1].count, edited[1].count), (2, 1))
        self.assertEqual(steps[1].balances, (0, 1, 1, 1, 1))
        self.assertEqual(steps[1], cascade.Stage(2, 0, 0, edited[1].balances))

    @skipUnless(LARGE, "set RULE30_PRIME_CASCADE=1 for the three-test orbit")
    def test_three(self):
        ops = ((Inst("x", "1211", "0011"),), (Inst("y", "1112", "0011"),))
        _, stages, edited = cascade.replay(self.program, {"x": 1, "y": 1}, "1", ops, at=0)
        self.assertEqual([p.count for p in stages], [1, 1, 0])
        self.assertEqual([p.count for p in edited], [1, 0, 1])
        self.assertEqual(stages[2].balances, (0, 0, 0, 0))
        self.assertEqual(edited[2].balances, (0, 1, 2, 3))

    @skipUnless(LARGE, "set RULE30_PRIME_CASCADE=1 for weighted inputs")
    def test_weighted(self):
        program = cascade.tally.compile_terms((("~x", 1),))
        for x in (0, 1):
            _, (stage,), _ = cascade.replay(program, {"x": x}, "", ())
            self.assertEqual((stage.count, stage.decision), (1-x, x))
