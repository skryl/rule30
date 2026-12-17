from itertools import product
from unittest import TestCase

from research.double_relay.restore.double_relay_restore import install, location
from research.general.orbits.orbits import cone


def step(x):
    return x ^ (x >> 1 | x >> 2)


class OrbitSwitchTest(TestCase):
    def test_all_rows(self):
        # The input tails agree, so this interval contains every difference.
        k = 4
        states = [install(a, 5, k=k, l=4) for a in range(1 << k)]
        self.assertEqual(len({s[1:] for s in states}), 1)
        site = states[0].site
        left = -70*states[0].date//13
        right = site+20+22*k
        raw = [int(cone(s.row, left, right)[::-1], 2) for s in states]
        t = 0
        for i, phase in product(range(k), (2, 3)):
            tick, j = location(site, i, phase)
            while t < tick:
                raw = list(map(step, raw))
                t += 1
            for a, x in enumerate(raw):
                if phase == 2 or not a % (1 << i):
                    self.assertEqual(x ^ raw[a ^ (1 << i)], 1 << (j-tick-left))


class OrbitCountTest(TestCase):
    def test_inverse_tail(self):
        from research.double_relay.orbit.double_relay_orbit import launch
        from research.general.orbits.orbits import sample

        for a, k in [(0, 0), (1, 1), (17, 6), (512, 10)]:
            st = launch(a, k=k)
            self.assertEqual(st, launch(a, k=k, backend="python"))
            margin = -st.row.start+4*len(st.row.left)
            windows = [(st.lag, st.lag-st.base-margin, st.base+10+margin)]
            _, (data,) = sample(st.row, windows, backend="python")
            self.assertEqual(int(data[::-1], 2), st.raw << margin)
            self.assertEqual(st.raw & 31, 27 if a == 0 else 19)

    def test_reroute(self):
        from research.double_relay.orbit.double_relay_orbit import launch
        from research.general.orbits.orbits import sample

        for x, i, phase in ((0, 0, 2), (0, 4, 3), (20, 2, 3), (13, 4, 2)):
            st = launch(x, k=5, edit=(i, phase))
            alt = launch(x ^ (1 << i), k=5)
            self.assertEqual(st.raw, alt.raw)
            windows = [(st.lag, st.lag-st.base-300, st.base+310)]
            _, (data,) = sample(st.row, windows, backend="python", flip=location(0, i, phase))
            self.assertEqual(int(data[::-1], 2), st.raw << 300)

    def test_both_signs(self):
        from research.double_relay.orbit.double_relay_orbit import replay

        left = replay(0, b=2)
        right = replay(0, b=2, edit=(0, 3))
        self.assertEqual(left.period, right.period)
        self.assertEqual(left.period, 32768)
        self.assertEqual(left.distances, (2, 3, 7, 8))
        self.assertEqual(right.distances, (1, 3, 10, 13))
        self.assertEqual(left.signed, (-3, -4, -5, -6))
        self.assertEqual(right.signed, (2, 3, 4, 5))
        self.assertEqual(right, replay(1, b=2))

    def test_raw_contacts(self):
        from research.double_relay.orbit.double_relay_orbit import launch, replay
        from research.general.orbits.orbits import sample

        for edit in [None, (0, 2)]:
            st = launch(0, edit=edit)
            r = replay(0, edit=edit)
            for v in r.visits:
                if v.launch:
                    continue
                d = r.distances[v.digit] % 2
                t = 3-d
                windows = [(v.tick, v.site-1, 6), (v.tick+t, v.site-1+t, 2)]
                _, (early, late) = sample(st.row, windows, backend="python",
                                          flip=location(0, *edit) if edit else None)
                self.assertEqual(int(early[4+d]), v.control)
                self.assertEqual(int(early[1]), v.opening)
                self.assertEqual(int(late[1]), v.output)
                self.assertEqual(int(late[0]) ^ int(early[0]), v.change_b)

    def test_positive_phase(self):
        from research.double_relay.orbit.double_relay_orbit import install, launch, period

        st = launch(0, k=0)
        row = install(0, b=5, k=0)
        self.assertEqual(row.left, row.right)
        raw = st.raw
        t = 5*period(raw)-st.lag
        for _ in range(t):
            raw = step(raw << 2)
        self.assertEqual(row.start, -st.base-2*t)
        self.assertEqual(int(row.data[::-1], 2), raw)
        self.assertEqual(cone(row, -st.base, 10), cone(st.row, -st.base, 10))

    def test_bad_width(self):
        from research.double_relay.orbit.double_relay_orbit import replay

        with self.assertRaises(ValueError):
            replay(0, b=3, width=2, count=2)
