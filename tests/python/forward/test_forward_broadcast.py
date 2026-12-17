"""Regenerate the proof inputs and replay ordinary forward ticks."""
from research import REPO_ROOT
from dataclasses import astuple
from itertools import product
from pathlib import Path
import re
import unittest

from research.forward.broadcast import forward_broadcast as m
from research.forward.reach.forward_reach import toggle
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct


def proof(name):
    return (REPO_ROOT / "Rule30" / f"ForwardBroadcast{name}.lean").read_text(encoding="utf8")


class ForwardBroadcast(unittest.TestCase):
    def test_all_senders(self):
        entries = re.findall(r"^  \| (\d+|_),(true|false) => 0x([0-9a-f]+)$", proof("Source"), re.M)
        self.assertEqual(len(entries), 32)
        seen = set()
        for j, (index, e, seed) in enumerate(entries):
            self.assertEqual(2*(15 if index == "_" else int(index))+(e == "true"), j)
            data = bits(j, 5)[::-1]
            x = m.initial(data)
            self.assertEqual(int(bin(x)[2:][::-1], 2), int(seed, 16))
            u = direct(x, 429, 6)
            w = bits(u >> 64, 5)
            a, b, c, d, e = data
            self.assertEqual(w, (1-a, *toggle((b, c), a), d, e))
            y = direct(u, 469, 20)
            v = bits(y >> 64, 5)
            self.assertEqual(y, m.packet(v))
            self.assertEqual(v[4], m.message(data))
            self.assertEqual(v[3:], toggle((d, e), 1-w[2-a]))
            seen.add(v)
            for edit in (1, 2):
                z = direct(u ^ (1 << (64+edit)), 69, 20)
                self.assertEqual(bits(z >> 67, 2), toggle((d, e), 1-w[2-a] ^ (edit == 2-a)))
        self.assertEqual(len(seen), 32)

    def test_all_dates(self):
        src = proof("Plans").split("def choices")[1].split("def dates")[0]
        src = src.replace("true", "1").replace("false", "0")
        rows = [tuple(map(int, g.split(","))) for g in re.findall(r"⟨([0-9,]+)⟩", src)]
        self.assertEqual(len(rows), 512)
        for code in range(32):
            for mode, p in enumerate(m.plans(code)):
                self.assertEqual(rows[16*code+mode], astuple(p))

    def test_direct(self):
        for i in (0, 1):
            s = m.short(i)
            x = m.initial(s.data)
            a = direct(x, s.site+5, 26)
            b = s.run(a, s.period)
            self.assertEqual((a ^ b) % (1 << (s.site+1)), 1 << s.site)
            v = m.visits(s)
            self.assertEqual([t.choice for t in v], [i, 1-i, 1-i, i, i])
            self.assertEqual([t.send[4] for t in v], [1-i]*5)
            for u, w in zip(v, v[1:]):
                self.assertEqual(u.result[:3], w.load[:3])
                self.assertEqual(w.choice, u.result[2] ^ s.dates.swap)

    def test_address_program(self):
        for i, f, g in product(range(2), repeat=3):
            s = m.short(i)
            v = m.visits(s, s.request(f, g)+(1, 0), 2)
            self.assertEqual(v[0].before[3:], (1, 0))
            self.assertEqual((v[0].choice, v[1].choice), (f, g))

    def test_all_receiver_inputs(self):
        for i in (0, 1):
            s = m.short(i)
            for j in range(32):
                data = bits(j, 5)
                v = m.operation(s.install(data), s)
                self.assertEqual(v.load[:3]+v.before[3:], data)

    def test_later_read(self):
        s = m.short(1)
        _, _, r, j, t = s.times
        x = s.run(s.install(), r)
        y = x ^ (1 << (s.site+2))
        delay = s.period+j-r
        for _ in range(5):
            x, y = (s.run(z, delay) for z in (x, y))
            targets = []
            for v in (x, y):
                old = s.cells(v)[3:]
                new = s.cells(s.run(v, t-j))[3:]
                targets.append(old[0] ^ new[0])
                self.assertEqual(new, toggle(old, targets[-1]))
            self.assertNotEqual(*targets)
            delay = s.period

    def test_far(self):
        for i, extra, mode in ((0, 3, 7), (1, 0, 1)):
            s = m.far(m.short(i).data, extra, mode)
            data = s.request(1, 0)+(0, 1)
            v, = m.visits(s, data, 1)
            self.assertEqual(v.choice, 1)
            self.assertEqual(v.after[3:], (1, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the physical comparison")
    def test_native(self):
        for s in (m.short(0), m.short(1), m.far(bits(7, 5), 12, 15)):
            x = s.install(s.request(1, 0)+(0, 0))
            m.check_native(x, s, m.operation(x, s))

    def test_invalid(self):
        for data in ((1, 1, 0, 0), (0, 1, 0, 2, 1)):
            with self.assertRaises(ValueError):
                m.initial(data)
            with self.assertRaises(ValueError):
                m.short().install(data)
        for code in (-1, 32):
            with self.assertRaises(ValueError):
                m.plans(code)
        with self.assertRaises(ValueError):
            m.short(2)
        with self.assertRaises(ValueError):
            m.far(bits(1, 5), 0, 16)
        with self.assertRaises(ValueError):
            m.visits(m.far(bits(1, 5), 3, 0), count=2)


if __name__ == "__main__":
    unittest.main()
