from itertools import product
import unittest

from research.general.orbits.orbits import sample
from research.penta.reed.penta_reed import MATCH, Q, alarm, compile_row, pack, replay, step, unpack
from research.general.rule30.rule30 import Program


class Reed(unittest.TestCase):
    def test_same_event(self):
        traces = [replay(w) for w in ("10", "01")]
        for bit, z in enumerate(traces):
            self.assertEqual([v.observed.bit for v in z[:2]], [0, 1])
            self.assertEqual([x.time for x in z[6:]], [9130511835, 9298284507])
            self.assertEqual([x.observed.bit for x in z[6:]], [0, bit])
            self.assertEqual(z[-1].observed.tick, 297545104224)
            self.assertEqual(z[-1].observed.site, 297545104185)
            self.assertEqual(z[-1].later, (10640465883, 10641522651)[bit])
            self.assertEqual(alarm(z[-1].later), not bit)
            self.assertTrue(all(not alarm(x.time) for x in z))
            self.assertEqual(step(MATCH, z[-1].time, 1-bit), traces[1-bit][-1].later)

    def test_small(self):
        for table in product(("", "0", "1"), repeat=2):
            p = Program(table)
            for w in ("0", "1", "01", "10", "11"):
                trace = replay(w, p, 7)
                for event in trace:
                    if event.time % 8:
                        self.assertEqual(pack(p, *unpack(p, event.time)), event.time)
        self.assertTrue(alarm(replay("1", Program(("",)), 8)[-1].later))

    def test_raw(self):
        for w in ("10", "01"):
            z = replay(w)
            requests = []
            for e in z:
                # Use an extra complete period on the same physical ray.
                period = 2**(1+e.rank)
                t = Q.P * (e.time % period + period)
                requests.append((t, t+e.observed.ray, 1))
            by_t = sorted(range(len(z)), key=requests.__getitem__)
            _, bits = sample(compile_row(w), [requests[i] for i in by_t])
            self.assertEqual(list(bits), [str(z[i].observed.bit) for i in by_t])


if __name__ == "__main__":
    unittest.main()
