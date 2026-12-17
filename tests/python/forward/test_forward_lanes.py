"""Regenerate the 512 schedules and replay physical pairs of stations."""
from research import REPO_ROOT
from dataclasses import astuple
from itertools import product
from pathlib import Path
import re
import unittest

from research.forward.lanes import forward_lanes as m
from research.forward.balance.forward_balance import twice
from research.forward.reach.forward_reach import toggle
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct


class ForwardLanes(unittest.TestCase):
    def test_all_dates(self):
        path = REPO_ROOT / "Rule30" / "ForwardLanesPlans.lean"
        src = path.read_text(encoding="utf8").split("def choices")[1].split("def plan")[0]
        src = src.replace("true", "1").replace("false", "0")
        rows = [tuple(map(int, g.split(","))) for g in re.findall(r"⟨([0-9,]+)⟩", src)]
        self.assertEqual(len(rows), 512)
        for code in range(32):
            for mode, p in enumerate(m.plans(code)):
                self.assertEqual(rows[16*code+mode], astuple(p), (code, mode))

    def test_direct_links(self):
        for i in (0, 1):
            link = m.short(i)
            s, b = link.sender, link.receiver
            senders, receivers, gates = m.visits(link)
            self.assertEqual(len(senders), 33)
            self.assertEqual(gates, (0, 1, 0, 1, 0))
            self.assertEqual([u.a for u in senders[::8]], [senders[0].a]*5)
            self.assertTrue(all(x.a != y.a for x, y in zip(senders, senders[1:])))
            self.assertTrue(all(x.a != y.a for x, y in zip(receivers, receivers[1:])))
            for station, rows in ((s, senders), (b, receivers)):
                stride = 1+twice(station.mode)
                for u, v in zip(rows, rows[stride:]):
                    self.assertNotEqual(u.choice, v.choice)

    def test_all_settings(self):
        for i in (0, 1):
            link = m.short(i)
            b = link.receiver
            guards = set()
            for first, second, c, d, e in product(range(2), repeat=5):
                values = b.plan.request(b.mode, first, second)+(c, d, e)
                x = link.install(values)
                _, r, delivery = m.passage(x, link)
                self.assertEqual(r.load, values)
                self.assertEqual(r.first[2:4], toggle((c, d), first))
                self.assertEqual(r.second[2:4], toggle(r.first[2:4], second))
                self.assertNotEqual(delivery[0].received, delivery[0].comparison)
                other = delivery[1]
                self.assertEqual(other.received == other.comparison, bool(other.guard))
                guards.add(other.guard)
            self.assertEqual(guards, {0, 1})

    def test_edit_receiver(self):
        for i in (0, 1):
            link = m.short(i)
            b = link.receiver
            first = b.times[3]
            w = direct(link.install(), b.site+5, first)
            z = w ^ (1 << (b.site+1))
            gap = b.period-first
            for k in range(5):
                w, z = (direct(x, b.site+5, gap) for x in (w, z))
                actual = []
                for x in (w, z):
                    r = m.read(m.snapshots(x, b.site+5, b.times), b)
                    r.verify(b)
                    actual.append(r)
                self.assertEqual(actual[0].choice ^ actual[1].choice, 1-k%2)
                self.assertEqual(actual[0].first[:2], (actual[1].first[0], 1-actual[1].first[1]))
                gap = b.period

    def test_far_both_orders(self):
        for i, gap, extra, mode in ((0, 63, 1, 0), (1, 128, 3, 9)):
            link = m.far(m.short(i).data, gap, mode, extra)
            b = link.receiver
            _, _, gates = m.visits(link, count=1)
            self.assertEqual(gates, (0,))
            _, _, gated = m.passage(link.install() ^ (1 << b.site), link)
            self.assertEqual(gated[1].guard, 1)
            self.assertEqual(gated[1].comparison, gated[1].received)
            self.assertEqual(link.departure(0)[1], link.sender.site+gap%2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the physical comparison")
    def test_native(self):
        for link in (m.short(0), m.short(1), m.far(bits(13, 5), 96, 7)):
            for n in (0, 1):
                x = link.install() ^ (n << link.receiver.site)
                m.check_native(x, link)

    def test_reject(self):
        for code in (-1, 32):
            with self.assertRaises(ValueError):
                m.plans(code)
        with self.assertRaises(ValueError):
            m.short(2)
        with self.assertRaises(ValueError):
            m.visits(m.short(), count=0)
        with self.assertRaises(ValueError):
            m.far(bits(0, 5), 1)
        with self.assertRaises(ValueError):
            m.visits(m.far(bits(0, 5)), count=2)
        with self.assertRaises(ValueError):
            m.short().install(bits(0, 4))


if __name__ == "__main__":
    unittest.main()
