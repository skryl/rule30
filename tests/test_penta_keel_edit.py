from itertools import islice, product
from unittest import TestCase, main

from research.penta.keel.penta_keel import MATCH, Orbit, Program, alarm, replay, scan
from research.penta.keel_edit.penta_keel_edit import DOUBLE, install, intervene


class Edit(TestCase):
    def test_full_exchange(self):
        for w, v in (("10", "01"), ("01", "10")):
            edited, report = intervene(w, MATCH, 3, 50)
            opposite = replay(v, MATCH, 53)
            self.assertEqual(edited, opposite[67:])
            self.assertEqual(report, alarm(opposite[-1].later))

    def test_growing(self):
        for k in (0, 1, 2, 17, 80, 256):
            trace, report = intervene("1", DOUBLE, k, k+1)
            self.assertTrue(report)
            self.assertEqual(len(trace), k+1)
            self.assertFalse(any(v.sample.bit for v in trace))
            self.assertFalse(any(alarm(v.u) for v in trace))

    def test_complements(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                other = "".join(str(1-int(b)) for b in w)
                x, y = install(w), install(other)
                self.assertEqual(x.start, y.start)
                self.assertEqual(x.data[1:], y.data[1:])
                self.assertNotEqual(x.data[0], y.data[0])
                trace = replay(w, MATCH, 8)
                self.assertEqual(list(islice(scan(MATCH, Orbit(x)), len(trace))), trace)

    def test_general(self):
        for w in ("1", "11", "110", "101"):
            for rules in (("10", "", "1"), ("0110", "11"), ("10", "011")):
                p = Program(rules)
                for k, (_, q) in enumerate(p.states(w, 8)):
                    if q:
                        intervene(w, p, k, 12)


if __name__ == "__main__":
    main()
