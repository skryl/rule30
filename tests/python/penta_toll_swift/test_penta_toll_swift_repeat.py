from collections import deque
import unittest

from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.penta.counter.penta_counter import Symbol, TRANSFER, encode
from research.penta_toll_swift.nine.penta_toll_swift_nine import Nine
from research.penta_toll_swift.repeat.penta_toll_swift_repeat import Repeat, copies, service
from research.penta.triad.penta_triad import Token, base, visit


class RepeatTests(unittest.TestCase):
    def test_root_exception(self):
        old, new = Nine(TRANSFER), Repeat(TRANSFER)
        j = old.root(old.tokens[0])
        self.assertEqual(j, 20)
        self.assertEqual([k for k in (18, 19, 20) if old.permit(k)], [18, 20])
        self.assertEqual([k for k in (18, 19, 20) if new.permit(k)], [20])
        self.assertFalse(new.permit(j//9))

    def test_all_roots(self):
        code = Repeat(TRANSFER)
        for a in code.tokens:
            for j in (code.root(a), code.period*100+code.root(a)):
                self.assertTrue(code.permit(j))
                self.assertFalse(code.permit(j//9))
                self.assertTrue(code.marked(j//9))
                self.assertFalse(code.marked(j//81))
                self.assertEqual(code.read(j)[0], a)

    def test_holds(self):
        code = Repeat(TRANSFER)
        for k in range(8192):
            dates = copies(code.period, k)
            opens = [i for i, j in enumerate(dates) if code.permit(j)]
            self.assertLessEqual(len(opens), 1)
            if code.permit(k//3):
                self.assertEqual(opens, [code.read(k//3)[1]])
            self.assertEqual([code.permit(j) for j in dates],
                             [code.permit(j+code.period*73) for j in dates])

    def test_frames(self):
        dummy = Token("base", Symbol("answer", ENTRY, False, ""))
        code = Repeat(PROGRAM, dummy)
        self.assertEqual(code.period, 9**36)
        for a in (code.tokens[0], dummy, code.tokens[-1]):
            j = code.root(a)+5*code.period
            for i in range(73):
                self.assertTrue(code.permit(j))
                j, = (k for k in copies(code.period, 3*j+i%3) if code.permit(k))

    def compare(self, program, x, y, n):
        code = Repeat(program)
        phase, pending = False, deque(base(encode(0, x, y)))
        events = list(service(code, 0, x, y, n))
        self.assertEqual(len(events), n)
        hits = []
        for i, e in enumerate(events):
            a = pending.popleft()
            self.assertEqual(a, e.token)
            phase, word, report = visit(program, phase, a)
            children = tuple(b for b in word if b is not None)
            self.assertEqual(tuple(code.read(j)[0] for j in e.sent), children)
            pending.extend(children)
            self.assertEqual(e.pending, len(pending))
            self.assertEqual(e.phase, phase)
            self.assertEqual(e.alarm is not None, report)
            if report:
                hits.append(i)
        return hits

    def test_transfer(self):
        self.assertEqual(self.compare(TRANSFER, 1, 0, 125), list(range(78, 125)))

    def test_growing(self):
        self.assertEqual(self.compare((("incX", 1), ("incY", 2), ("decY", 0, 0)), 0, 0, 600), [])
