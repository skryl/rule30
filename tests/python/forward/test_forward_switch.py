"""Compare all verified dates and sample ordinary full-period executions."""
from research import REPO_ROOT
from dataclasses import astuple
from itertools import product
from pathlib import Path
import re
import unittest

from research.forward.switch import forward_switch as m
from research.forward.reach.forward_reach import program, toggle
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits


def rows(file, count):
    """Read only the literal numeric and Boolean row data from the proof."""
    src = REPO_ROOT / "Rule30" / file
    table = src.read_text(encoding="utf-8")
    entries = re.findall(r"^  \| (\d+|_),(false|true) => (⟨.*?⟩)$", table, re.M | re.S)
    if len(entries) != 64:
        raise AssertionError("Expected two rows per phase")
    for i, (label, flip, record) in enumerate(entries):
        if (31 if label == "_" else int(label)) != i//2 or (flip == "true") != i % 2:
            raise AssertionError("Wrong row order")
        numbers = record.replace("false", "0").replace("true", "1")
        data = tuple(map(int, re.findall(r"\d+", numbers)))
        if len(data) != count:
            raise AssertionError(("row length", file, i))
        yield data


class ForwardSwitch(unittest.TestCase):
    def test_regenerate(self):
        main = list(rows("ForwardSwitchPlans.lean", 35))
        echoes = list(rows("ForwardSwitchEchoA.lean", 4))
        for extra in range(32):
            site = 12840+extra
            code = 16*((site-38) % 2) + (site-39)//2 % 16
            for flip, p in enumerate(m.plans(1, site)):
                record = astuple(p)
                k = 2*code+flip
                self.assertEqual(main[k], record[:11]+sum(p.endings, ()))
                self.assertEqual(echoes[k], record[-4:])

    def test_following_visits(self):
        e, s = m.short(1, 18)
        self.assertEqual(s.dates(), (158, 1364, 1484, 1596, 1696, 1718, 1742, 389, 629))
        data = s.request(1, 0)+(0, 0)
        self.assertEqual(data, (1, 1, 1, 0, 0))
        visits = m.visits(s, e, data, 6)
        self.assertEqual([v.primary for v in visits], [1, 0, 1, 1, 1, 0])
        self.assertEqual([v.echo for v in visits], [0, 1, 0, 1, 0, 1])
        for a, b in zip(visits, visits[1:]):
            self.assertEqual(a.second[1], b.load[1])
            self.assertEqual(a.finish[:3], b.load[:3])
            self.assertEqual(a.first[1:3], a.reload[1:3])
            self.assertEqual(a.second[1:3], tuple(1-b for b in a.load[1:3]))

    def test_all_commands(self):
        s = m.locate(0, 39, 7, 4096, 4096)
        for first, second in product(range(2), repeat=2):
            v = m.visits(s, 18, s.request(first, second)+(1, 1), 2)
            self.assertEqual((v[0].primary, v[1].primary), (first, second))

    def test_every_word(self):
        s = m.locate(1, 39, 14, 4096, 4096)
        for i in range(32):
            word = bits(i, 5)
            v = m.operation(s.install(word), s)
            self.assertEqual(v.load[:3]+v.first[3:], word)
            self.assertEqual(v.route[3:], toggle(word[3:], v.primary))
            self.assertEqual(v.first[2-word[0]], 1-word[2-word[0]])
            self.assertEqual(v.first[1+word[0]], word[1+word[0]])

    def test_later_edit(self):
        s = m.locate(1, 39, 14, 4096, 4096)
        t = s.dates()
        x = s.run(program(1, 1), t[4])
        z = x ^ (1 << (s.site+1))
        delay = (1 << 18)+t[7]-t[4]
        for _ in range(4):
            x, z = (s.run(y, delay) for y in (x, z))
            targets = []
            for v in (x, z):
                w = s.run(v, t[8]-t[7])
                u, r = s.cells(v), s.cells(w)
                targets.append(u[3] ^ r[3])
                self.assertEqual(r[3:], toggle(u[3:], targets[-1]))
            self.assertNotEqual(*targets)
            delay = 1 << 18

    def test_long_visit(self):
        for y, extra, u in ((0, 9, 15), (1, 48, 5)):
            s = m.far(y, extra, u)
            x = s.install(s.request(0, 1)+(1, 0))
            v = m.operation(x, s)
            self.assertEqual(v.primary, 0)
            self.assertEqual(v.route[3:], (1, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for physical replay")
    def test_native(self):
        for s in (m.locate(0, 39, 7, 4096, 4096), m.far(1, 0, 7)):
            x = s.install(s.request(1, 0)+(1, 0))
            m.check_native(x, s, m.operation(x, s))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            m.far(1, -1, 0)
        with self.assertRaises(ValueError):
            m.far(0, 5, 16)
        with self.assertRaises(ValueError):
            m.locate(1, 39, 1, 4, 4)
        with self.assertRaises(ValueError):
            m.plans(1, 38, 100, 100)
        s = m.locate(0, 39, 7, 4096, 4096)
        with self.assertRaises(ValueError):
            s.install((1, 0, 1, 0, 2))
        with self.assertRaises(ValueError):
            m.visits(s, 18, bits(1, 5), 0)


if __name__ == "__main__":
    unittest.main()
