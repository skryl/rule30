"""Ordinary forward checks of the old-command link and its interventions."""
from itertools import product
import unittest

from research.forward.reach import forward_reach as machine
from research.forward.wall.forward_wall import read
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import direct


class ForwardReach(unittest.TestCase):
    def test_header(self):
        for y, q in product(range(2), repeat=2):
            x = machine.program(y, q)
            self.assertEqual(x.bit_length(), 38)
            self.assertEqual(read(x, 1).z, q)
            self.assertEqual(read(x, 1).y, y)
            self.assertEqual(machine.program(y, 1-q), x ^ 256)
            for start in (x, machine.header(q), machine.header(1-q) ^ (1 << 4230)):
                width = start.bit_length()+12800
                day = direct(start, width, 6400)
                self.assertEqual(day >> (width-4260), machine.header(q))

    def test_all_arrivals(self):
        # Test all 32 schedules and all free receiver inputs at contact.
        for code, (i, j, k, direct_order, swap) in enumerate(machine.PLANS):
            self.assertTrue(0 <= i < j < k <= 2129)
            seen = [set(), set()]
            d = 4261 - code//16
            off = 2-direct_order, 1+direct_order, 3+swap, 4-swap

            def records(word):
                return tuple((word >> (d+o)) & 1 for o in off)

            for raw in range(16):
                loaded = []
                for q in range(2):
                    phase = code % 16
                    initial = direct(machine.header(q), 4260+2*phase, phase) >> (2*phase)
                    x = initial | (1 << d) | (raw << (d+1))
                    x = direct(x, d+5, i)
                    a = records(x)[:2]
                    loaded.append(a)
                    x = direct(x, d+5, j-i)
                    first, second = records(x)[:2], records(x)[2:]
                    seen[q].add(a+second)
                    self.assertEqual(first, machine.toggle(a, q))
                    x = direct(x, d+5, k-j)
                    self.assertEqual(records(x)[2:], machine.toggle(second, first[1-q]))
                self.assertEqual(*loaded)
            self.assertEqual([len(s) for s in seen], [16, 16])

    def test_controller(self):
        for y, q in product(range(2), repeat=2):
            r = machine.Request(q, 1-y, y, q, y, 3*y+q)
            x, (link,) = machine.compile_bank(y, [r])
            self.assertEqual(link.tap, 8)
            z = machine.before_launch(x)
            s = read(z, 1)
            self.assertEqual((s.address, s.y, s.z), (1, y, 1-q))
            self.assertEqual((direct(z, 7, 2) >> 6) & 1, 0)
            self.assertEqual(direct(z, x.bit_length(), 8), x)
            outcome = machine.advance(x, link)
            self.assertEqual(outcome.loaded, r.first)
            self.assertEqual(outcome.second, r.second)
            self.assertEqual(outcome.q, q)
            self.assertEqual(outcome.relayed, machine.toggle(r.second, 1-r.first[1-q]))

    def test_bank(self):
        requests = [machine.Request(0, 0, 1, 1, 0, 30), machine.Request(1, 0, 0, 1, 1, 11),
                    machine.Request(0, 1, 0, 0, 1, 53)]
        x, links = machine.compile_bank(1, requests, 0)
        self.assertEqual(x >> (x.bit_length()-4260), machine.header(0))
        for i, (r, link) in enumerate(zip(requests, links)):
            self.assertEqual(link.marker-link.tap, 12831+r.extra)
            op = machine.advance(x, link)
            self.assertEqual((op.loaded, op.second, op.q), (r.first, r.second, r.q))
            if i:
                self.assertGreater(link.tap, links[i-1].marker+4200)
                y, _ = machine.compile_bank(1, requests[:i], r.q)
                self.assertEqual(x & ((1 << y.bit_length())-1), y)

    def test_geometry(self):
        links = [machine.Link(37, 12839+i) for i in range(32)]
        self.assertEqual(set(l.code for l in links), set(range(32)))
        for l in links:
            self.assertEqual(sorted(l.offsets), [1, 2, 3, 4])
            self.assertEqual({l.site(0), l.site(1)}, {l.marker+1, l.marker+2})
            self.assertEqual(l.code, machine.Link(37, l.marker+32).code)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the physical replay")
    def test_physical(self):
        requests = [machine.Request.parse("10110"), machine.Request(0, 1, 0, 0, 0, 31)]
        x, links = machine.compile_bank(0, requests)
        seed = machine.before_launch(x)
        for link in links:
            result = machine.advance(x, link)
            machine.check_native(seed, link, result)

    def test_invalid(self):
        for s in ("", "0000", "1010a", "101010"):
            with self.assertRaises(ValueError):
                machine.Request.parse(s)
        with self.assertRaises(ValueError):
            machine.Link(29, 30)
        with self.assertRaises(ValueError):
            machine.Request(0, 0, 0, 0, 0, -1)
        with self.assertRaises(ValueError):
            machine.compile_bank(2, [])
        with self.assertRaises(ValueError):
            machine.header(2)


if __name__ == "__main__":
    unittest.main()
