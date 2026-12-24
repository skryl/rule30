"""Control table tests and arithmetic routes for the two Prism sensors."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_prism import (
    Control, DIMENSION, INITIAL, L, LANES, W, decision, moved, picture,
    rates, read, route, sensor,
)


class TestEscortPrism(TestCase):
    def test_sizes(self):
        self.assertEqual(DIMENSION, 882*12343)
        _, c, s = rates(DIMENSION)
        self.assertEqual(c*W, 64910840578775258505984000)
        self.assertEqual(10**9*(s-20), 2844395021644848000000000000)
        self.assertEqual(L*(19+19+1+6), 1110870)

    def test_steps(self):
        # Quantized motion is monotone in the carry. Test the extremes
        # for every input of each finite mode, including unused slots.
        for d in (882, DIMENSION):
            for mode, count in (("gate", 19), ("wait", 19), ("back", 1), ("hear", 6)):
                for k in range(count):
                    for b in (("00", "01", "10", "11") if mode == "gate" else ("0", "1")):
                        for c in (0, 1, 2, 3, L-1):
                            result = decision(d, Control(mode, k, c), b)
                            if result is None:
                                self.assertEqual((mode, b[1]), ("gate", "0"))
                            else:
                                _, m = result
                                self.assertGreater(m.tick, 0)
                                self.assertLessEqual(m.tick, 10**9*(rates(d)[2]-20))
                                self.assertLessEqual(max(m.left, m.right), 2*m.tick)

    def test_sensor(self):
        self.assertEqual(sensor(*INITIAL), (31665, -14341, 2))
        self.assertEqual(len(list(read(DIMENSION, lambda _: "10"))), 1)
        for m in ("back", "wait", "hear"):
            v = picture(m, 1, 2, 37028)
            self.assertEqual(sensor(*v)[-1], 1)
            self.assertEqual(sensor(*v)[1], 408+v[1].tick
                             -(v[1].right if m == "back" else v[1].left))

    def test_all_back_carries(self):
        # gcd(3,24686) = 1, so this goes through every residue.
        r = 10**7
        t = r*L
        state = picture("back", 0, r, t)
        seen = set()
        for k in range(1, L+1):
            seen.add(state[0].carry)
            state = moved(state[1], decision(DIMENSION, state[0], "1"))
            self.assertEqual(state, picture("back", 0, r+k, t+(L-2)*k))
        self.assertEqual(len(seen), L)

    def test_program(self):
        # Use five real labels in the extended 12343-label table.
        # incX, incY, drain X, drain Y, halt.
        slots = 12343*147
        states = [(0, 0, 0), (1, 1, 0), (2, 1, 1), (2, 0, 1),
                  (3, 0, 1), (3, 0, 0), (4, 0, 0)]
        js = [147*pc+21+slots*(13*7**k*2**x*3**y-12)
              for k, (pc, x, y) in enumerate(states)]
        end = route(DIMENSION, list(zip(js, js[1:], (3, 2, 12, 6, 18, 6))))
        self.assertGreater(end.tick, 10**30)

    def test_large(self):
        rng = Random(65)
        for h in LANES:
            d = DIMENSION
            for _ in range(30):
                j = 147*rng.randrange(2**170)+21
                a = 42*d//h
                n = a*(j//d+1)+21+147*rng.randrange(d//147)
                route(d, [(j, n, h)])


if __name__ == "__main__":
    main()
