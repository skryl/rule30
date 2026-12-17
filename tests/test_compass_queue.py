from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import Observer, body, encode, header, launch, replay
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


class TestCompassQueue(TestCase):
    def test_body(self):
        for n in range(8):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                num = body(word)
                self.assertEqual(num, int(("".join("0"+b+"1" for b in word)+"0")[::-1], 2))
                self.assertLess(num, 1 << (3*n))
                self.assertEqual(num & 1, 0)
                for j in (0, 2, 72, 311):
                    old = launch(j, "1"+word)-1
                    new = launch(j+3, word+"101")-1
                    keep = ((1 << (3*n))-1) << (j+3)
                    self.assertEqual((old ^ (old >> 1)) & keep, (new ^ (new >> 1)) & keep)
                    self.assertEqual(new+1, launch(j+3, word)+(body("101") << (j+3+3*n)))

    def test_table(self):
        self.assertEqual(header(Program(("",))), "0")
        self.assertEqual(header(Program(("1", "0"))), "1101")
        self.assertEqual(header(Program(("0", ""))), "0100")
        self.assertEqual(header(Program(("10",))), "11001")
        p = Program(("", "01", "1101", "00", "0"*134+"1"))
        data = header(p)
        width = len(data)//len(p.rules)
        for i, rule in enumerate(p.rules):
            self.assertEqual(int(data[i*width:(i+1)*width][::-1], 2), body(rule)//2)

    def test_full_patch(self):
        p = Program(("1",))
        x = encode(p, "1", "python")
        y = encode(p, "11", "python")
        q = Board(0, header(p))
        self.assertEqual(x.start, -2*(q.P*7+1))
        self.assertEqual((x.left, x.right, x.data[0], x.data[-1]), ("0", "0", "1", "1"))
        t = q.P*(launch(0, "11")-launch(0, "1"))
        self.assertEqual(sample(x, [(t, t+y.start, len(y.data))], "python")[1], [y.data])

    def test_empty_is_distinct_from_zero(self):
        p = Program(("1",))
        _, a = replay(p, "", backend="python")
        _, b = replay(p, "0", backend="python")
        self.assertEqual([(e.head.bit, e.end) for e in a], [(None, 192)])
        self.assertEqual([(e.head.bit, e.end) for e in b], [("0", 192), (None, 1728)])

    def test_rule_change(self):
        # The first output is consumed on phase 1, the second on phase 0.
        _, events = replay(Program(("1", "0")), "1")
        self.assertEqual([e.head.bit for e in events], ["1", "1", "0", None])
        self.assertEqual([e.phase for e in events], [0, 1, 0, 1])
        self.assertEqual([e.count for e in events], [3, 2, 0, 0])
        self.assertEqual([e.end for e in events], [12544, 80128, 129280, 522496])
        self.assertEqual(events[0].marks, (10496,))

    def test_restore_band(self):
        p = Program(("0", ""))
        x = encode(p, "10")
        observer = Observer(x, 2, len(header(p)))
        q = observer.board()
        e = observer.observe()
        self.assertEqual(e.end, 65792)
        self.assertEqual([r.bit for r in e.search], ["0", None])
        self.assertEqual(e.saved, "1011100110000000000000000000001")
        k = e.search[-1].address
        self.assertEqual(k, 6)
        for t in range(e.search[-1].end+q.P, e.end, q.P):
            self.assertNotEqual(observer.band(q, t, k), e.saved)
        self.assertEqual(observer.band(q, e.end, k), e.saved)
        observer.verify()
        _, events = replay(p, "10")
        self.assertEqual([r.head.bit for r in events], ["1", "0", "0", None])
        self.assertEqual([e.end for e in events], [65792, 71936, 121088, 514304])

    def test_growth_and_repetition(self):
        _, (e,) = replay(Program(("10",)), "1", steps=1)
        self.assertEqual((e.end, len(e.marks)), (156160, 17))
        _, repeated = replay(Program(("1",)), "1", steps=3)
        self.assertEqual([r.head.address for r in repeated], [0, 3, 6])
        self.assertEqual([r.head.bit for r in repeated], ["1"]*3)
        self.assertEqual(repeated[-1].end, 64*(7*512-7))

    def test_marked_empty_appendant(self):
        p = Program(("1", ""))
        x = encode(p, "1")
        obs = Observer(x, 2, len(header(p)))
        self.assertIsNone(obs.marked(1))
        self.assertEqual(obs.marked(0), 256)
        self.assertEqual(obs.observe().count, 3)
        self.assertEqual(obs.marked(1), 14592)
        self.assertEqual(obs.observe().count, 0)
        self.assertIsNone(obs.marked(0))
        self.assertIsNone(obs.marked(1))
        self.assertTrue(obs.observe().halted)
        obs.verify()

    def test_invalid(self):
        for call in (lambda: body("2"), lambda: launch(-1, ""), lambda: Observer(Row("1"), 2, 1),
                     lambda: replay(Program(("1",)), "1", 0)):
            with self.assertRaises(ValueError):
                call()
