from unittest import TestCase

from research.double_relay.radix.double_relay_radix import SPIN, Table, compile_table, current, install, position, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def reference(y, table):
    """Independent interpreter using only ordinary INC and DECJZ steps."""
    pc, x = "check0", 0
    visits = []
    while True:
        visits.append((pc, x, y))
        if pc.startswith("check"):
            digit = int(pc[-1])
            if not y:
                visits.append(("stop" if table.accept[digit] else "sink", x, y))
                return visits
            y -= 1
            pc = "give1" if digit == 3 else "check"+str(digit+1)
        elif pc.startswith("give"):
            i = int(pc[-1])
            x += 1
            pc = "pull" if i == 4 else "give"+str(i+1)
        elif pc == "pull":
            if y:
                y -= 1
                pc = "push"
            else:
                pc = "first0"
        elif pc == "push":
            x += 1
            pc = "pull"
        elif pc.startswith(("first", "second")):
            v, r = int(pc[-1]), pc.startswith("second")
            if x:
                x -= 1
                pc = ("pay" if r else "second")+str(v)
            else:
                a = table.jump[v][r]
                pc = "check0" if a == v else ("inc" if v < a else "dec")+str(abs(a-v))
        elif pc.startswith("pay"):
            y += 1
            pc = "first"+str((int(pc[-1])+1) % 4)
        elif pc.startswith(("dec", "inc")):
            i = int(pc[-1])
            if pc.startswith("dec"):
                if not y:
                    raise AssertionError("underflow")
                y -= 1
            else:
                y += 1
            pc = "check0" if i == 1 else pc[:3]+str(i-1)
        else:
            raise AssertionError(pc)


class RadixTest(TestCase):
    def test_table(self):
        # All eight possible inputs and four possible replacement digits.
        for k in range(4):
            table = Table(tuple(((v+k) % 4, (v-k) % 4) for v in range(4)), SPIN.accept)
            code = compile_table(table)
            for a in range(4):
                for b in (0, 1):
                    self.assertEqual(code.jump[a][b ^ (a & 1)], table.jump[2*b+a//2][a % 2])

    def test_program(self):
        for table in (SPIN, Table(((3, 0), (2, 3), (0, 1), (3, 0)), (1, 1, 0, 0))):
            for y in (*range(4, 16), 19, 24, 33):
                with self.subTest(y=y, table=table):
                    row = install(y, table)
                    trace = replay(row)
                    expected = reference(y, table)
                    self.assertEqual([v[1:] for v in trace.visits], expected)
                    self.assertTrue(all(0 < b.tick-a.tick <= 390 for a, b in
                                        zip(trace.visits, trace.visits[1:])))
                    self.assertEqual(trace.hits, (trace.date,) if expected[-1][0] == "stop" else ())
                    for d in trace.decisions:
                        self.assertEqual(d.written, table.jump[d.quotient % 4][d.digit % 2])

    def test_pair(self):
        left, right = install(22), install(23)
        self.assertEqual([i+left.start for i, (a, b) in
                          enumerate(zip(left.data, right.data, strict=True)) if a != b], [4531])
        a, b = replay(left), replay(right)
        self.assertEqual(a.decisions, ((1040, 4051, 2, 11, 0), (1950, 3631, 0, 4, 0),
                                       (2600, 3331, 0, 2, 1)))
        self.assertEqual(b.decisions, ((1040, 4051, 3, 11, 2), (1950, 3631, 2, 5, 1),
                                       (2600, 3331, 1, 2, 3)))
        self.assertEqual(a.hits, (9806,))
        self.assertEqual(b.hits, ())
        for trace, amounts in ((a, [22, 8, 4, 1]), (b, [23, 10, 5, 3])):
            self.assertEqual([v.y for v in trace.visits if v.label == "check0"], amounts)

    def test_change_at_empty(self):
        # Changing only the actual zero-test site leaves its amounts
        # untouched. All later labels and amounts follow the other orbit.
        for y, other, k in ((22, 23, 0), (23, 22, 0), (23, 21, 1)):
            row = install(y)
            alt = replay(install(other))
            plain = replay(row)
            changed = replay(row, k)
            t = plain.decisions[k].tick
            self.assertEqual(plain.decisions[k].quotient, alt.decisions[k].quotient)
            self.assertEqual([v for v in changed.visits if v.tick <= t],
                             [v for v in plain.visits if v.tick <= t])
            self.assertEqual([v for v in changed.visits if v.tick > t],
                             [v for v in alt.visits if v.tick > t])
            self.assertEqual(changed.hits, alt.hits)
            self.assertNotEqual(changed.hits, plain.hits)

    def test_current(self):
        for y in (22, 23):
            row = install(y)
            m, w, _ = position(row)
            trace = replay(row)
            expected = {v.tick: v[1:] for v in trace.visits}
            ticks = (0, 3, 4, 9, 520, 654, 655, 656, 660, 662, 666,
                     1040, 1041, 1042, 1043, 1044, 1430, 1950, 1951,
                     2080, 2340, 2600, 2601, 2602, 2604, 2990, 2991)
            right = 54*m+72+w+max(ticks)
            _, raw = sample(row, [(t, -16, right+17) for t in ticks])
            for t, data in zip(ticks, raw, strict=True):
                z = Row(data, -16)
                self.assertEqual(position(z), (m, w, t))
                self.assertEqual(current(z), expected.get(t))
            for d in trace.decisions:
                self.assertEqual(raw[ticks.index(d.tick)][16+d.site], str(d.digit % 2))
                self.assertEqual(expected[d.tick][1:], (0, d.quotient))

    def test_longer(self):
        a, b = replay(install(46)), replay(install(47))
        amounts = lambda trace: [v.y for v in trace.visits if v.label == "check0"]
        self.assertEqual([abs(x-y) for x, y in zip(amounts(a), amounts(b), strict=True)],
                         [1, 2, 1, 2, 1])
        self.assertEqual([abs(x.quotient-y.quotient) for x, y in
                          zip(a.decisions, b.decisions, strict=True)], [0, 1, 0, 1])
        self.assertNotEqual(a.hits, b.hits)

    def test_invalid(self):
        for y in (0, 1, 2, 3, -1, None):
            with self.assertRaises(ValueError):
                install(y)
        with self.assertRaises(ValueError):
            install(4, Table(((4, 4),)*4, (0,)*4))
        for edit in (-1, 0, 1):
            with self.assertRaises(ValueError):
                replay(install(4), edit)
