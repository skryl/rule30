from unittest import TestCase

from research.two.expand_flight.two_expand_flight import ROUTES, controller, replay
from research.two.expand.two_expand import Order, control, tick


class FlightTest(TestCase):
    def test_rates(self):
        for name in ("double", "even", "triple"):
            op = Order(name)
            for n in range(1, 7):
                speed = control(op, (4*n) % 24)[1]
                self.assertEqual((780+ROUTES[speed][0])*n, 702*tick([op], 0, n)[1])

    def test_raw(self):
        for speed, n, target in [("slow", 1, 1404), ("fast", 2, 2106), ("middle", 3, 3510)]:
            for noise in (None, 30):
                result = replay(speed, n, noise=noise)
                self.assertEqual(result.duration, target)
                self.assertEqual(result.size, 309+144*target)
                self.assertEqual(result.prefix_hits, ((), ()))
                self.assertEqual(result.reports, ((), (target, target+17, target+34)))

    def test_cone(self):
        for speed in ROUTES:
            short = controller(speed, 1, 128)
            self.assertEqual(short, controller(speed, 1, 2065) % 2**128)

    def test_reject(self):
        for speed, n in (("unknown", 1), ("slow", 0)):
            with self.assertRaises(ValueError):
                replay(speed, n)
