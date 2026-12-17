from itertools import product
from unittest import TestCase

from research.double_relay.reuse.double_relay_reuse import CUTS, _load, parallel, profile, repeat, shape, trial
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def evolve(x, t):
    for _ in range(t):
        x ^= x >> 1 | x >> 2
    return x


class ReuseTest(TestCase):
    def test_ordinary(self):
        for d, q, c in product(range(4), range(2), range(2)):
            a = (d-q) % 4
            self.assertEqual(trial(d, q, c), (a, 2-c, a//2, 1-c, (a-1+c) % 4))
            self.assertEqual(shape(d, q, c) ^ shape(d ^ 2, q, c), 1 << 4)
            self.assertEqual(shape(d, q, c) ^ shape(d ^ 1, q, c), 1 << 9)
            self.assertEqual(shape(d, q, c) ^ shape(d, q ^ 1, c), 1 << 22)
            self.assertEqual(shape(d, q, c) ^ shape(d, q, c ^ 1), 1 << 68)

    def test_independent_edits(self):
        for d, q, c, u, e, p in product(range(4), range(2), range(2),
                                         range(4), range(2), range(2)):
            for tail in (0, 0xffff, 0x5009215, 0x134aa2fa):
                t = trial(d, q, c, stored=u, east_high=e, command=p, upper=tail)
                self.assertEqual(t, ((d-q) % 4, 2-c, u//2, e, (u-p) % 4))

    def test_lower_independence(self):
        target = "1001101011010010"*9+"001"
        low = len(target)
        for d in (1, 3):
            data = _load(d, 1, target, 42, "python")
            for c, e, p, s in product(range(2), repeat=4):
                raw = int((data+str(c)+"10101011111")[::-1], 2)
                y = evolve(raw, 11) ^ (e << (low+50))
                z = evolve(y, 2) ^ (p << (low+46))
                v = evolve(z, 27) ^ (s << (low+4))
                w = evolve(v, 2)
                self.assertEqual(w & ((1 << low)-1), int(target[::-1], 2))
                self.assertEqual(w >> low & 3, 2+(d//2 ^ c ^ e ^ p ^ s))

    def test_parallel_bank(self):
        for d, q, c in product(range(4), range(2), range(2)):
            for a, k in ((0, 0), (0, 12), (1, 12), (11, 6), (2**78, 79)):
                r = parallel(d, q, c, a, k, upper=317)
                u = (d-q) % 4
                enable = u//2
                self.assertEqual(r, ((u-1+c) % 4, enable, (a-enable) % (1 << k),
                                     enable*int(a == 0)))

    def test_transfer(self):
        widths = (0, 9, 13, 21, 1, 2, 15, 65)
        for q in range(2):
            out = repeat(widths, q, upper=103)
            tick, site = 0, 0
            for i, (a, k) in enumerate(zip(out, widths, strict=True)):
                c = q ^ (i % 2)
                self.assertEqual(a, (tick, site, c, 2-c, 2, 1-c, 1+c, 1-c,
                                     ((1 << k)-1)*(1-c), 4*(1-c), 1-c))
                if i:
                    self.assertEqual(a.eastern, out[i-1].rewritten)
                    self.assertEqual(a.rewritten, out[i-1].eastern)
                tick += 239+13*k
                site -= 114+9*k

    def test_three_single_site_changes(self):
        widths = (2, 0, 6, 1, 10, 4, 7)
        for c in range(2):
            ordinary, opposite = repeat(widths, c), repeat(widths, 1-c)
            for cut in CUTS:
                result = repeat(widths, c, edit=(2, cut))
                self.assertEqual(result[:2], ordinary[:2])
                self.assertEqual(result[2][:5], ordinary[2][:5])
                self.assertEqual(result[2][7:], opposite[2][7:])
                self.assertEqual(result[3:], opposite[3:])
                self.assertEqual(result[2].rewritten,
                                 (ordinary if cut == "main" else opposite)[2].rewritten)

    def test_absolute_probe(self):
        widths = (1, 3, 4, 2)
        data = profile(widths)
        self.assertTrue(data.endswith(profile(widths[:2], "python")))
        self.assertEqual(len(data), sum(353+22*k for k in widths))
        row = Row(data+"01", -len(data), "0110100", "100011")
        for cut in [None, *CUTS]:
            result = repeat(widths, 0, edit=(1, cut) if cut else None)
            flip = None
            if cut:
                dt, dx = CUTS[cut]
                flip = result[1].tick+dt, result[1].site+dx
            windows = []
            for a, k in zip(result, widths, strict=True):
                t, j = a.tick, a.site
                windows.extend([(t, j, 2), (t+11, j-7, 6), (t+11, j-53, 6),
                                (t+40, j-24, 6), (t+42, j-26, 2),
                                (t+107+13*k, j-56-9*k, 8)])
            _, data = sample(row, windows, flip=flip)
            for i, a in enumerate(result):
                cmd, east, first, last, guard, packet = data[6*i:6*i+6]
                self.assertEqual(cmd, str(a.command)+"1")
                for text, expected in ((east, a.eastern), (first, a.first), (last, a.rewritten)):
                    self.assertEqual(2*int(text[0])+int(text[5]), expected)
                self.assertEqual(guard, str(a.enabled)+"1")
                self.assertEqual(int(packet[::-1], 2), 178 if a.enabled else 78)

    def test_bad_inputs(self):
        for args in ((4, 0, 0), (1, 2, 0), (2, 1, -1)):
            with self.assertRaises(ValueError):
                trial(*args)
        for edit in ((1, "east"), (0, "other")):
            with self.assertRaises(ValueError):
                repeat([1], 0, edit=edit)
        with self.assertRaises(ValueError):
            parallel(3, 1, 0, 257, 8)
        with self.assertRaises(ValueError):
            repeat([-1], 1)
