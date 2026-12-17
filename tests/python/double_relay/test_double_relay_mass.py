from unittest import TestCase

from research.double_relay.mass.double_relay_mass import current, install, position, replay, weight
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def program():
    """Independent finite control table, with one INC, DECJZ or HALT per label."""
    p = {"give1": ("incX", "give2"), "give2": ("incX", "first2")}
    for v in range(4):
        p[f"check{v}"] = ("decY", f"check{v+1}" if v < 3 else "give1",
                          "stop" if v in (1, 2) else "sink")
        p[f"pay{v}"] = "incX", f"first{(v+1) % 4}"
        h = v % 2
        for r in (0, 1):
            dest = ((0, 2), (1, 3), (1, 3), (0, 2))[v][r]
            n = (0, 1, 2, 7)[v]
            target = f"pull{h}_{dest}"
            if dest:
                target = f"give_{h}_{dest}_{dest-1}"
            if n:
                target = f"take1_{h}_{dest}_{n-1}"
            label = "second" if r else "first"
            nonzero = "pay" if r else "second"
            p[label+str(v)] = "decY", nonzero+str(v), target
    for h in (0, 1):
        for dest in range(4):
            root = f"pull{h}_{dest}"
            p[root] = "decX", f"take0_{h}_{dest}_{10 if h else 2}", "check0"
            for n in range(12):
                target = f"give_{h}_{dest}_{n-1}" if n else root
                p[f"give_{h}_{dest}_{n}"] = "incY", target
                for short in (0, 1):
                    give = dest if short else (4, 4, 12, 12)[dest]
                    target = f"give_{h}_{dest}_{give-1}" if give else root
                    if n:
                        target = f"take{short}_{h}_{dest}_{n-1}"
                    p[f"take{short}_{h}_{dest}_{n}"] = "decX", target, "sink"
    return p


def reference(y):
    table = program()
    pc, x = "check0", 0
    visits = []
    while pc in table:
        visits.append((pc, x, y))
        inst = table[pc]
        if inst[0] == "incX":
            pc, x = inst[1], x+1
        elif inst[0] == "incY":
            pc, y = inst[1], y+1
        elif inst[0] == "decX":
            pc, x = (inst[1], x-1) if x else (inst[2], 0)
        else:
            pc, y = (inst[1], y-1) if y else (inst[2], 0)
    return visits+[(pc, x, y)]


class MassTest(TestCase):
    def test_program(self):
        rates = set()
        for w in (1, 2, 3, 4, 5, 11):
            for digit in range(4):
                y = weight(w, digit)
                with self.subTest(y=y):
                    trace = replay(install(y))
                    expected = reference(y)
                    self.assertEqual([v[1:] for v in trace.visits], expected)
                    self.assertEqual(trace.hits, (trace.date,) if expected[-1][0] == "stop" else ())
                    self.assertTrue(all(0 < b.tick-a.tick <= 390 for a, b in
                                        zip(trace.visits, trace.visits[1:])))
                    self.assertEqual(len(trace.decisions), w.bit_length())
                    for a, b in zip(trace.groups, trace.groups[1:]):
                        if b.group:
                            self.assertEqual((a.debit, a.credit), (a.x-b.x, b.y-a.y))
                            rates.add((a.debit, a.credit))
        self.assertEqual(rates, {(4, 4), (4, 12), (12, 4), (12, 12)})

    def test_one_site(self):
        left, right = install(62), install(63)
        self.assertEqual([i+left.start for i, (a, b) in
                          enumerate(zip(left.data, right.data, strict=True)) if a != b], [4531])
        a, b = replay(left), replay(right)
        self.assertEqual(a.decisions[0], (650, 4231, 2, 31, 4, 0))
        self.assertEqual(b.decisions[0], (650, 4231, 3, 31, 12, 2))
        self.assertEqual(a.hits, (9806,))
        self.assertEqual(b.hits, ())
        self.assertEqual([v.y for v in a.visits if v.label == "check0"], [62, 8, 4, 1])
        self.assertEqual([v.y for v in b.visits if v.label == "check0"], [63, 26, 5, 3])

    def test_switch(self):
        for y, other, k in ((62, 63, 0), (63, 62, 0), (63, 21, 1), (21, 63, 1)):
            row = install(y)
            alt = replay(install(other))
            plain = replay(row)
            changed = replay(row, k)
            t = plain.decisions[k].tick
            self.assertEqual(plain.decisions[k].x, alt.decisions[k].x)
            self.assertEqual([v for v in changed.visits if v.tick <= t],
                             [v for v in plain.visits if v.tick <= t])
            self.assertEqual([v for v in changed.visits if v.tick > t],
                             [v for v in alt.visits if v.tick > t])
            self.assertEqual(changed.hits, alt.hits)
            self.assertNotEqual(changed.hits, plain.hits)

    def test_groups(self):
        for w in (6, 11):
            a, b = (replay(install(12*w+r)) for r in (2, 3))
            for j in range(w//2+1):
                x, y = a.groups[j], b.groups[j]
                self.assertEqual((x.tick, y.tick), (130*(w+j+1),)*2)
                self.assertEqual((x.x, y.x), (12*(w//2-j),)*2)
                self.assertEqual(y.y-x.y, 8*j+2)
            left = [v.y for v in a.visits if v.label == "check0"]
            right = [v.y for v in b.visits if v.label == "check0"]
            for i, (u, v) in enumerate(zip(left, right, strict=True)):
                self.assertEqual(abs(u-v), 8*(w >> i)+2 if i % 2 else 1)

    def test_current_after_edit(self):
        row = install(62)
        m, w, _ = position(row)
        t, site, *_ = replay(row).decisions[0]
        left, right = -4000, 54*m+72+w+7000
        _, (data,) = sample(row, [(t, left, right)])
        original = Row(data, left)
        i = site-left
        edited = Row(data[:i]+"1"+data[i+1:], left)
        self.assertEqual(current(original), ("first3", 31, 0))
        self.assertEqual(current(edited), ("second3", 31, 0))
        times = (651, 652, 658, 659, 660, 780, 781, 791, 792, 803, 804,
                 910, 1040, 1430, 1690, 1950, 2340, 2470, 2600, 2601, 2990, 2991)
        for base, y in ((original, 62), (edited, 63)):
            visits = {v.tick: v[1:] for v in replay(install(y)).visits}
            _, rows = sample(base, [(s-t, -16, right-3000) for s in times])
            for s, raw in zip(times, rows, strict=True):
                z = Row(raw, -16)
                self.assertEqual(position(z), (m, w, s))
                self.assertEqual(current(z), visits.get(s))

    def test_repeated_growth(self):
        trace = replay(install(65))
        self.assertEqual([v.y for v in trace.visits if v.label == "check0"], [65, 98, 17, 26, 5, 3])

    def test_invalid(self):
        for y in (0, 1, 2, 3, 6, 7, 10, 11, 18, 19, -1, None):
            with self.assertRaises(ValueError):
                install(y)
        for edit in (-1, 0, 1):
            with self.assertRaises(ValueError):
                replay(install(4), edit)
