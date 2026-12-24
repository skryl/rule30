"""Compare straight wires with record-by-record front/rear transfer."""

from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_dispatch import (
    filler, install, lows, patch, periodic, plus, port, program, rail, tap,
)


def by_records(g, lines, i, frames):
    stock = program(g, lines)
    skip = program(g, ((0, 0),))
    j = 8*g*i
    x, y = (g+2)*i, j
    t = r = 0
    raw = {}
    for s in range(8*g*frames):
        k, a = divmod(s, 8*g)
        a -= g+1
        if 0 <= a < g:
            z = (g+2)*k+a+2
            deadline = x+int(not y)
            if z > deadline:
                raise AssertionError("sample is past the proven domain")
            when = t+795+15*z
            raw[(when, when+408-r-1134, 1)] = int(not (y and z == deadline))
            if a == 0:
                raw[(when, when+408-r-1135, 1)] = int(y > 0 or z != deadline)
        w = skip[s % len(skip)] if s < j else stock[s % len(stock)]
        x, y = x+int(not y), y-1 if y else w
        t += 14850+1140*w
        r += 21796+1687*w
    return raw


class TestDispatch(TestCase):
    def test_address(self):
        for lines, g in [
            ((None, (0, 1)), 2), (((0, 0), None), 3), (((1, 0), (1, 1)), 3),
            (((2, 2), (0, 1), None), 7), (((5, 0), (3, 1), (1, 2)), 11),
        ]:
            for i in range(14):
                raw = by_records(g, lines, i, 20)
                active = lines[i % len(lines)]
                a = None if active is None else active[0]
                self.assertEqual(lows(g, (None, *range(g)), 20, raw.pop), [(i, a)])
                self.assertFalse(raw)

    def test_exterior(self):
        g, i = 2, 1
        self.assertEqual(len(filler(g)), 181116*g)
        a = install(g, (None, (0, 1)), i)
        b = install(g, ((0, 0),), i)
        self.assertEqual((a.data, a.start), (b.data, b.start))
        self.assertNotEqual(a.left, b.left)
        idle = periodic(g, (None, (0, 1)), 0)
        for offset in (0, 1, 407, 1024, 21796, 181116*g-1, 181116*g, 10**8):
            pos = a.start-1-offset
            self.assertEqual(a[pos], idle[pos])

    def test_stride(self):
        for g in (2, 6, 55844732):
            for a in (None, 0, 1, g-1):
                for k in (0, 1, 6789012345678):
                    p = port(g, k, a)
                    self.assertEqual(plus(p, rail(g, 1)), port(g, k+1, a))
                    self.assertGreaterEqual(2*p.time, p.rays)
                    self.assertEqual(tap(p)[0], p.time)

    def test_inputs(self):
        with self.assertRaises(ValueError):
            patch(1, 3)
        with self.assertRaises(ValueError):
            patch(2, -1)
        with self.assertRaises(ValueError):
            port(2, 1, 2)


if __name__ == "__main__":
    main()
