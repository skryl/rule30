from unittest import TestCase

from research.double_relay.guard.double_relay_guard import (Batch, _border, _digit, digit_period, install,
                                profile, repeat, replay, word)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def evolve(raw, n):
    for _ in range(n):
        raw ^= raw >> 1 | raw >> 2
    return raw


class GuardTest(TestCase):
    def test_local_table(self):
        for d in range(4):
            self.assertEqual(2*(word(d) >> 4 & 1)+(word(d) >> 9 & 1), d)
            for q in range(2):
                for tail in range(256):
                    z = word(d) + ((2+q+4*tail) << 22)
                    v = evolve(z, 11)
                    self.assertEqual(v & 15, 6)
                    self.assertEqual(2*(v >> 4 & 1)+(v >> 9 & 1), (d-q) % 4)
                    self.assertEqual(evolve(v, 2) & 3, 2+(v >> 4 & 1))
                    self.assertEqual(evolve(v ^ 16, 2) & 3, 3-(v >> 4 & 1))
                    self.assertEqual(_border(z, 13)[11:], "21")

    def test_lower_unaffected(self):
        target = "101110010100111011"*7
        for d in range(4):
            data = _digit(d, target, "python")
            for q in range(2):
                for suffix in ("", "1011111010", "0001011001"):
                    raw = int((data+str(q)+"1"+suffix)[::-1], 2)
                    stage = evolve(raw, 11)
                    for flip in range(2):
                        y = evolve(stage ^ (flip << (len(target)+4)), 2)
                        self.assertEqual(y & ((1 << len(target))-1), int(target[::-1], 2))
                        self.assertEqual(y >> len(target) & 3, 2+(((d-q) % 4)//2 ^ flip))

    def test_two_registers(self):
        for a, b in ((0, 0), (0, 13), (1, 0), (19, 287)):
            xs = (Batch(a, 5), Batch(b, 10))
            on, off = install(xs, 4), install(xs, 3)
            self.assertEqual(on.site, off.site)
            diff = [i+on.row.start for i, (p, q) in
                    enumerate(zip(on.row.data, off.row.data, strict=True)) if p != q]
            self.assertEqual(diff, [on.site+7])
            for bit in (0, 1):
                r = replay(xs, 3+bit)
                left, right = r.payments
                self.assertEqual(left[2:], (bit, a, (a-bit) % 32, bit*(a == 0), 4*bit*(a == 0)))
                cmd = bit*(a == 0)
                self.assertEqual(right[2:], (cmd, b, (b-cmd) % 1024, cmd*(b == 0), 4*cmd*(b == 0)))
                self.assertEqual(r.hits, (r.date,) if bit and not (a or b) else ())

    def test_mask_and_width(self):
        xs = (Batch(0, 0), Batch(0, 11), Batch(2, 7), Batch(0, 16, 1))
        for state in range(5):
            r = replay(xs, state)
            self.assertEqual([a.after for a in r.payments],
                             [0, 2047, 1, 65535] if state == 4 else [0, 0, 2, 65535])
            self.assertEqual(r.hits, (5906,))
            self.assertEqual(r.date, 5906)
            self.assertEqual([a.tick for a in r.payments], [132, 340, 691, 990])

    def test_stream(self):
        widths = (3,)*9
        p = repeat(widths, 1)
        for i, item in enumerate(p):
            self.assertEqual(item, (249*i, -124*i, 1-i % 2, 1+i % 2, i % 2,
                                    7*(i % 2), 4*(i % 2), i % 2))

    def test_late_sign_switch(self):
        widths = (0, 2, 7, 3, 10, 11, 33, 4)
        for q in (0, 1):
            on = repeat(widths, q)
            off = repeat(widths, 1-q)
            changed = repeat(widths, q, edit=2)
            self.assertEqual(changed[:2], on[:2])
            self.assertEqual(changed[2][:4], on[2][:4])
            self.assertEqual(changed[2][4:], off[2][4:])
            self.assertEqual(changed[3:], off[3:])
            self.assertEqual([x.after for x in changed],
                             [(2**k-1)*x.high for x, k in zip(changed, widths, strict=True)])

    def test_physical_probe(self):
        widths = (1, 6, 2, 8, 3)
        data = profile(widths, "python")
        self.assertTrue(data.endswith(profile(widths[:3], "python")))
        self.assertEqual(data, profile(widths))
        observations = repeat(widths, 0)
        row = Row(data+"01", -len(data), left="10111", right="1100")
        requests = []
        for p, k in zip(observations, widths, strict=True):
            requests.extend([(p.tick, p.site, 2),
                             (p.tick+11, p.site-7, 6),
                             (p.tick+13+13*k, p.site-9-9*k, 2),
                             (p.tick+78+13*k, p.site-39-9*k, 8)])
        _, bits = sample(row, requests)
        for i, p in enumerate(observations):
            first, write, command, packet = bits[4*i:4*i+4]
            self.assertEqual(first, str(p.incoming)+"1")
            self.assertEqual(2*int(write[0])+int(write[5]), p.written)
            self.assertEqual(command, str(p.high)+"1")
            self.assertEqual(int(packet[::-1], 2), 178 if p.high else 78)

    def test_period(self):
        self.assertEqual([digit_period(d) for d in range(4)],
                         [(5112, 23785), (4862, 23785), (2434, 23785), (978, 23785)])

    def test_invalid(self):
        for amount, width, mask in ((4, 2, 16), (0, -1, 16), (-1, 2, 16), (0, 4, 32)):
            with self.assertRaises(ValueError):
                Batch(amount, width, mask)
        with self.assertRaises(ValueError):
            repeat([2, 2], 1, edit=2)
        with self.assertRaises(ValueError):
            repeat([-1], 1)
        with self.assertRaises(ValueError):
            install([], 5)
