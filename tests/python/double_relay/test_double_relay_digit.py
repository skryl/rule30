from unittest import TestCase

from research.double_relay.digit.double_relay_digit import FEEDBACK, Table, current, install, maps, position, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.five_maps.two_five_maps import compile_map, execute


MIXED = Table(((2, 1), (1, 3), (0, 2), (3, 0)), (1, 0, 0, 1))


def reference(w, q, table):
    # An ordinary instruction interpreter without geometric stages,
    # division, parity calculations, inferred labels or timing information.
    pc, x, y = "openY", 0, w
    visits = []
    while True:
        visits.append((pc, q, x, y))
        if pc == "openY":
            if not y:
                visits.append(("stop" if table.accept[q] else "sink", None, x, y))
                return visits
            y -= 1
            pc = "gift"
        elif pc == "gift":
            x += 1
            pc = "extra" if q in (1, 3) else "back"
        elif pc in ("extra", "add"):
            x += 1
            pc = "back"
        elif pc == "back":
            pc = "first"
            if y:
                y -= 1
                pc = "add"
        elif pc == "first":
            if x:
                x -= 1
                pc = "second"
            elif q in (1, 3):
                pc = "trim"
            else:
                q, pc = table.jump[q][0], "openY"
        elif pc == "second":
            if x:
                x -= 1
                pc = "pay"
            else:
                q, pc = table.jump[q][1], "openY"
        elif pc == "pay":
            y += 1
            pc = "first"
        elif pc == "trim":
            if not y:
                raise AssertionError("underflow")
            y -= 1
            q, pc = table.jump[q][0], "openY"
        else:
            raise AssertionError(pc)


class DigitTest(TestCase):
    def test_all_transitions(self):
        # Check every possible source and destination for both digits.
        for delta in range(4):
            table = Table(tuple(((q+delta) % 4, (q^delta)) for q in range(4)), FEEDBACK.accept)
            for w in (1, 2):
                choices = list(maps(w, table))
                i = w+1+w//2
                for q, s in enumerate((0, 1, 3, 4)):
                    z = execute(compile_map(choices[i]), s)
                    self.assertEqual(z in (1, 4), (q+w) % 2)
                    z = execute(compile_map(choices[i+1]), z)
                    z = execute(compile_map(choices[i+2]), z)
                    self.assertEqual(z, (0, 1, 3, 4)[table.jump[q][(w+q) % 2]])

    def test_program(self):
        for table in (FEEDBACK, MIXED):
            for w in (0, 1, 2, 3, 4, 7):
                for q in range(4):
                    with self.subTest(w=w, q=q, table=table):
                        row = install(w, q, table)
                        m, size, t = position(row)
                        self.assertEqual((size, t), (w, 0))
                        self.assertEqual((row.start, row.left, row.right), (-66*m, "10", "0"))
                        expected = reference(w, q, table)
                        trace = replay(row)
                        self.assertEqual([v[1:] for v in trace.visits], expected)
                        self.assertTrue(all(0 < b.tick-a.tick <= 390
                                            for a, b in zip(trace.visits, trace.visits[1:])))
                        self.assertEqual(trace.visits[-1].tick, 130*(len(list(maps(w, table)))-1)+1)
                        self.assertEqual(trace.hits, (13*m+4,) if expected[-1][0] == "stop" else ())
                        self.assertEqual(len(trace.decisions), w.bit_length())

    def test_one_site(self):
        w = 5
        left, right = install(w, 2), install(w, 3)
        m = position(left)[0]
        self.assertEqual(m, 754)
        self.assertEqual(left.start, right.start)
        self.assertEqual([i+left.start for i, (a, b) in
                          enumerate(zip(left.data, right.data, strict=True)) if a != b],
                         [6*m+7])
        for c, row in enumerate((left, right)):
            trace = replay(row)
            self.assertEqual(trace.decisions, ((5, 1170, 3991, 1-c),
                                               (2, 2080, 3571, 1-c), (1, 2730, 3271, c)))
            self.assertEqual([(v.tick, v.x) for v in trace.visits if v.label == "first" and not v.y],
                             [(780, 5+c), (1820, 3-c), (2600, 2-c)])
            self.assertEqual(trace.hits, (9806,) if c else ())

    def test_empty_wire(self):
        for w, q, table in ((5, 2, FEEDBACK), (5, 3, FEEDBACK), (9, 0, MIXED)):
            row = install(w, q, table)
            m = position(row)[0]
            trace = replay(row)
            tests = [v for v in trace.visits if v.label in ("first", "second") and v.x == 0]
            windows = [(v.tick, 6*m-60*(v.tick//130)+7, 1) for v in tests]
            _, bits = sample(row, windows)
            self.assertEqual([int(b) for b in bits], [v.label == "second" for v in tests])
            self.assertEqual([int(b) for b in bits], [j.odd for j in trace.decisions])

    def test_edit(self):
        for table in (FEEDBACK, MIXED):
            w = 5
            for q in (2, 3):
                left, right = install(w, q, table), install(w, q ^ 1, table)
                other = replay(right)
                for i in range(w.bit_length() if table == FEEDBACK else 1):
                    trace = replay(left, i)
                    t = trace.decisions[i].tick
                    self.assertEqual([v for v in trace.visits if v.tick <= t],
                                     [v for v in replay(left).visits if v.tick <= t])
                    self.assertEqual([v for v in trace.visits if v.tick >= t+260],
                                     [v for v in other.visits if v.tick >= t+260])
                    self.assertEqual(trace.hits, other.hits)

    def test_current_rows(self):
        for table in (FEEDBACK, MIXED):
            row = install(4, 3, table)
            m, w, _ = position(row)
            visits = {v.tick: v[1:] for v in replay(row).visits}
            ticks = sorted(set(visits) | {3, 4, 129, 132, 133, 1400, 1564, max(visits)-2})
            hi = 54*m+72+w+max(ticks)
            _, data = sample(row, [(t, -128, hi+129) for t in ticks])
            for t, raw in zip(ticks, data, strict=True):
                z = Row(raw, -128)
                self.assertEqual(position(z), (m, w, t))
                self.assertEqual(current(z), visits.get(t))

    def test_invalid(self):
        for args in ((-1,), (0, 4), (1, 0, Table(((0, 1),), (0,)*4)),
                     (1, 2, Table(((0, 4),)*4, (0,)*4))):
            with self.assertRaises(ValueError):
                install(*args)
        for edit in (-1, 1, 0):
            with self.assertRaises(ValueError):
                replay(install(1, 0), edit)
        with self.assertRaises(ValueError):
            position(Row("11", right="1"))
