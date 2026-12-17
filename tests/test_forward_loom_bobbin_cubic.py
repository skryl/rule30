"""Check clock cost, inert guards, raw assignment sites and complete Bobbin continuations."""
import unittest

from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import prepare, release, replay, route, timer
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, scan, send
from research.general.rule30.rule30 import words


def turn(digits, cycles):
    q, u = 0, tuple(map(int, digits))
    for _ in range(cycles):
        q, u = send(q, u)
        if q:
            raise AssertionError("cursor escaped before release")
    return "".join(map(str, u))


class CubicTest(unittest.TestCase):
    def test_arbitrary_run_length(self):
        for n in range(14):
            for k in (0, 1, 4, 9):
                s = release(n, k)
                self.assertLessEqual(len(s), 35*n**3+k)
                self.assertEqual(turn(s, 2*n), "3"*k)
        self.assertEqual(len(release(10, 1)), 1206)
        self.assertEqual(len(release(100, 1)), 469641)

    def test_banks(self):
        for d in range(13):
            for n in (0, 1, 7):
                self.assertEqual(turn(timer(d).fill(n), d), "3"*n)
                for r in range(5):
                    group = route(d, r)
                    self.assertEqual(turn(group.fill(n), d), str(r)*n)
                    self.assertLessEqual(len(group.fill(n)), 140*(d//2)**3+15+n)

    def test_single_sites(self):
        for k in (0, 1, 2, 6, 9):
            a, sites = prepare("0"*11, k)
            self.assertEqual(len(set(sites)), 11)
            for p, j in enumerate(sites):
                b, same = prepare("0"*p+"1"+"0"*(10-p), k)
                self.assertEqual(same, sites)
                self.assertEqual(b, a[:j]+"1"+a[j+1:])

    def test_all_cursor_values(self):
        for k in (0, 1, 2, 3, 4):
            for data in words(5):
                z = replay(data, k, 50)
                self.assertEqual(z.copy % 5, len(data) % 5)

    def test_direct(self):
        for bits, launch, same in [("010100001", 22020, 22054), ("010100000", 21980, 22009)]:
            z = replay(bits, 8, 1000)
            self.assertEqual((z.size, z.launch, z.copy), (6265, launch, same))
            tape, _ = prepare(bits, 8)
            for t, (_, w) in enumerate(SOURCE.states(tape, same)):
                if t == launch:
                    self.assertEqual(scan(t, w), scan(0, bits))
            self.assertEqual((t, w), (same, z.queue))

    def test_bad(self):
        for action in (lambda: release(-1, 2), lambda: release(1, -3),
                       lambda: route(2, 5), lambda: prepare("x", 1),
                       lambda: prepare("", -1), lambda: replay("0", 0, -1)):
            with self.assertRaises(ValueError):
                action()
