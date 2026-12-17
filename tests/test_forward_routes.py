"""Regenerate the phase tables, replay complete visits and check alarms."""
from research import REPO_ROOT
from pathlib import Path
import re
import unittest

from research.forward.routes import forward_routes as m
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits


class ForwardRoutes(unittest.TestCase):
    def test_plans(self):
        path = REPO_ROOT / "Rule30" / "ForwardRoutesPlans.lean"
        rows = re.findall(r"^  \| (\d+|_) =>\s*⟨(.*?)⟩", path.read_text(), re.M | re.S)
        self.assertEqual(len(rows), 64)
        for site in range(12840, 12872):
            code = 16*((site-38) % 2)+(site-39)//2 % 16
            for flip, p in enumerate(m.plans(1, site)):
                i = 2*code+flip
                idx, data = rows[i]
                self.assertEqual(idx, str(i) if i < 63 else "_")
                ns = data.replace("false", "0").replace("true", "1")
                given = tuple(int(s.strip(), 0) for s in ns.split(","))
                words = tuple(sum(t << (12*j) for j, t in enumerate(g)) for g in p.tails)
                self.assertEqual(given, (p.load, p.route, p.shift, p.bias, p.swap, p.sign, *words))

    def test_reloaded(self):
        s = m.short(1, 18)
        self.assertEqual((s.site, s.period, s.loop), (39, 262144, 4))
        x = s.install(s.request(1))
        self.assertEqual(x, 0x33239e3d1e1)
        events = m.visits(s, x, 6)
        self.assertEqual([v.pulse for v in events], [False, True, False, False, False, True])
        for v, w in zip(events, events[1:]):
            self.assertEqual(v.finish, w.load)
            self.assertEqual(w.route, s.plan.select(v.finish))
            self.assertEqual(v.load[1], 1-w.load[1])
        off = x ^ (1 << (s.site+1))
        self.assertFalse(any(v.pulse for v in m.visits(s, off, 5)))

    def test_arms(self):
        for y in (0, 1):
            s = m.short(y, 18)
            for j in range(16):
                v = bits(j, 4)
                event = m.operation(s, s.install(v))
                self.assertEqual(event.load, v)
                self.assertEqual(event.pulse, v == s.target)
            for n in [None, *range(s.loop)]:
                v = s.request(n)
                for k in range(16):
                    self.assertEqual(v == s.target, k % s.loop == n)
                    v = s.next(v)

    def test_raw_edits(self):
        s = m.short(0, 18)
        x = s.install((0, 1, 0, 1))
        v = m.operation(s, x)
        _, _, _, _, t = s.dates(v.load[0])
        z = s.run(x, t)
        for high in range(8):
            w = z ^ (high << (s.site+1))
            g = m.operation(s, s.run(w, s.period-t))
            self.assertEqual(g.load, s.state(w))
            self.assertEqual(g.route, s.plan.select(g.load))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for native replay")
    def test_native(self):
        for s in (m.short(0, 18), m.far(1, 0, 0, (31, 11)), m.far(0, 39, 1, (4, 14))):
            x = s.install((1, 0, 0, 1))
            m.check_native(s, x, m.operation(s, x))

    def test_invalid(self):
        s = m.short(1, 18)
        for bad in ((1, 1, 0), (0, 1, 0, 2)):
            with self.assertRaises(ValueError):
                s.install(bad)
        with self.assertRaises(ValueError):
            s.request(s.loop)
        with self.assertRaises(ValueError):
            m.plans(1, 38)
        with self.assertRaises(ValueError):
            m.far(1, 0, 0, (4, 32))
        with self.assertRaises(ValueError):
            m.visits(m.far(1, 0, 0, (4, 11)), 1, 1)
