from itertools import product
from unittest import TestCase

from research.compass.chime.compass_chime import Line, decode, encode, phase, span
from research.compass.gray.compass_gray import Words, state
from research.compass.sweep.compass_sweep import check, compare, observe, path, replay, stage, step, target
from research.general.orbits.orbits import sample


class TestCompassSweep(TestCase):
    def test_prefix_and_clock(self):
        for n in range(2048):
            u = state(n)
            v = step(u)
            jobs = path(n)
            k = jobs[-1]
            self.assertEqual(k, target(n))
            self.assertEqual((u.x ^ v.x, u.y ^ v.y),
                             ((0, 1 << (k//2)) if k % 2 else (1 << (k//2), 0)))
            self.assertEqual(u.bit(k), u.bit(k+1))
            self.assertTrue(all(u.bit(j) != u.bit(j+1) for j in jobs[:-1]))
            delay = sum((33+16*j) << j for j in jobs[:-1])
            self.assertEqual(phase(v.index())-phase(n), 2*delay+span(k, False))
            self.assertGreater(v.index(), n)

    def test_mass(self):
        n, seen = 0, set()
        for _ in range(1024):
            k = target(n)
            seen.add(k)
            a = (n ^ (n >> 2)).bit_count()
            if n.bit_length() == k:
                self.assertLessEqual(a, 2*len(path(n)))
            n ^= (2 << k)-1
            self.assertGreaterEqual((n ^ (n >> 2)).bit_count(), a+int(k == 0))
        self.assertTrue(set(range(45)) <= seen)

    def test_readings(self):
        for data in ("", "10"):
            inputs = set()
            for m in range(4):
                line = Line(state(2*m), data)
                gate = stage(line, 0)
                self.assertEqual(gate.address, 0)
                inputs.add((1-gate.latch, gate.peer))
                self.assertEqual(gate.promote, (1-gate.latch) ^ gate.peer)
                check(line, observe(line), state(2*m))
            self.assertEqual(inputs, set(product(range(2), repeat=2)))

    def test_full_rows(self):
        for n, data in ((0, ""), (4, "0")):
            u = state(n)
            v = step(u)
            t = observe(Line(u, data)).next_tick
            x, y = encode(u, data), encode(v, data)
            self.assertEqual(decode(x, len(data)), (u, data))
            self.assertEqual(decode(y, len(data)), (v, data))
            _, (bits,) = sample(x, [(t, t+y.start-1, len(y.data)+2)])
            self.assertEqual(bits, "0"+y.data+"0")

    def test_serial(self):
        _, log = replay(Words(0, 0), 14, "1")
        self.assertEqual(log[8][0].path, (0, 4))
        self.assertEqual(log[12][0].path, (0, 1, 5))
        self.assertEqual((log[-1][0].next_tick, log[-1][2]), (124032, Words(6, 5)))

    def test_feedback(self):
        _, result = compare(14)
        self.assertEqual((result.edit, result.intermediate), ((15904, 15877), 2))
        self.assertEqual(result.ordinary.tick, result.alternate.tick)
        self.assertEqual(result.ordinary.tick, 21664)
        self.assertEqual((result.ordinary.path, result.alternate.path), ((2, 3), (2, 3, 6)))
        self.assertEqual(result.altered, result.alternate.stages[-2])
        self.assertEqual(result.ordinary.next_tick, 46528)
        self.assertEqual(result.excluded_through, 54752)
        self.assertEqual(result.alternate.next_tick, 145344)

    def test_twin(self):
        for j in range(1, 14):
            n = (1 << j)-1
            b = n ^ (2 << j)
            while target(n) != j-1:
                self.assertEqual(path(n), path(b))
                n, b = step(state(n)).index(), step(state(b)).index()
            self.assertEqual(path(b), path(n)+(j+2,))
            self.assertEqual([i for i in range(j+4) if state(n).bit(i) != state(b).bit(i)],
                             [j, j+1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            target(-1)
        with self.assertRaises(ValueError):
            compare(4)
        with self.assertRaises(ValueError):
            replay(Words(0, 0), 0)
