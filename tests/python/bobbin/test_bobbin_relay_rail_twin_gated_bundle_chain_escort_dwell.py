"""Independent test vectors for Dwell's five courses and delay table."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell import (
    BACK, GATE, LANES, LEAVE, LINE, check, decode, departure, jump, listen,
    lit, marker, plus, rates, spot, wall,
)


class TestEscortDwell(TestCase):
    def test_line(self):
        self.assertEqual(LINE, (370275, 543348))
        self.assertEqual(BACK, (370260, 543348))
        self.assertEqual(543348*rates(4314)[1], 10192926356331264000)

    def test_lanes(self):
        self.assertEqual(len(set(map(departure, LANES))), 5)
        for h in LANES:
            jump(spot(h), LEAVE)
        for a, b in zip(LANES, LANES[1:]):
            jump(wall(a), wall(b))

    def test_wait(self):
        for d in (6, 24, 4314):
            stride = rates(d)[2]
            for h in LANES:
                for w in (1, 2, 17):
                    hits = {}
                    for m in range(1, w+1):
                        for index in LANES:
                            hot = index == h and m == w
                            p = plus(wall(stride*m, -40*m), spot(index))
                            hits[lit(p)] = str(int(hot))
                            if hot:
                                break
                    self.assertEqual(listen(GATE, stride, hits.pop),
                                     (h, wall(stride*w+21, -40*w-42)))
                    self.assertFalse(hits)

    def test_positions(self):
        rng = Random(318)
        for d in (6, 24, 120, 4314):
            beta, c, s = rates(d)
            for h in LANES:
                a, r = 42*d//h, rng.randrange(d)
                b = rng.randrange(a+1, 64*d)
                w = marker(d, r, a, b)[1]
                self.assertLess(w, 1152*d)
                for k in (1, w, 1152*d-1):
                    p = beta*r+s*k+h
                    self.assertEqual(decode(d, p%c), (r, k, h))
                j = d*rng.randrange(1, 2**127)+r
                _, n, _ = check(d, j//2, j, a, b)
                self.assertEqual(n, a*(j//d)+b)
                self.assertEqual(check(d, j//2, j, a, b, True)[1], n+42-h)

    def test_false_positive(self):
        self.assertEqual(marker(24, 0, 84, 121), (12, 1452))
        t, n, _ = check(24, 576, 576, 84, 121)
        self.assertEqual((t, n), (369273570960, 2137))
        t, n, p = check(24, 576, 576, 84, 121, True)
        self.assertEqual((t, n), (376531170960, 2167))
        self.assertEqual(p.time, 361471521196831665)
        self.assertEqual(408+p.time-p.rays, -168929252303630340)

    def test_return_view(self):
        # Arithmetic check of the stock budget and light cone. The
        # corresponding physical equalities are proved in Dwell.Fence.
        t, _, _ = check(24, 576, 576, 84, 121)
        for d in (6, 24, 4314):
            beta, period, stride = rates(d)
            for j in (1, 576, 2**127):
                end = beta*j+(stride-40)*1452
                for margin in (0, 346175, 346176, 40_000_000*d*j):
                    layers = (margin+2*BACK.time)//BACK.rays+1
                    start = 12343*layers
                    self.assertGreater(layers*BACK.rays, margin+2*BACK.time)
                    self.assertEqual(2*start, (14+24672)*layers)
                    self.assertLessEqual(start+j*period, end)
                    for m in (start, end):
                        a = wall(m, -2*m)
                        b = wall(m-layers, -2*m+370290//15*layers)
                        self.assertEqual(a.time, b.time)
                        self.assertEqual(a.rays-b.rays, layers*BACK.rays)
        period = rates(24)[1]
        self.assertEqual((t-24686)//period+1, 637)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            marker(6, 1, 13, 14)
        with self.assertRaises(ValueError):
            departure(7)


if __name__ == "__main__":
    main()
