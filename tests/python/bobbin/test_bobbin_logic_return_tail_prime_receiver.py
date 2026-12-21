from unittest import TestCase, skipUnless

from research import REPO_ROOT
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_receiver as rx
from research.general.orbits.orbits import EXE, first


class ReceiverTest(TestCase):
    def test_layout(self):
        self.assertEqual(len(set(rx.PINS)), 16)
        self.assertLess(max(rx.PINS), 25)
        text = (REPO_ROOT / "Rule30/BobbinLogicTailPrimeRotorTable.lean").read_text()
        self.assertIn(str(list(rx.PINS)).replace(" ", ""), text)
        w = (3, 0, 2, 7, 1)
        r = rx.compile_row(w)
        self.assertEqual(len(r.template), 30122+534*len(w)+928*sum(w))
        self.assertEqual(r.tick, 18940+360*len(w)+480*sum(w))
        zero = r.row(0)
        for i in range(len(w)):
            test = r.row(1 << i)
            changes = [j+test.start for j, (a, b) in enumerate(zip(zero.data, test.data))
                       if a != b]
            self.assertEqual(changes, [r.inputs[i]])
            self.assertEqual(test.data[changes[0]-test.start], "1")
        with self.assertRaises(ValueError):
            r.row(1 << len(w))
        with self.assertRaises(ValueError):
            rx.compile_row((1, -3))

    @skipUnless(EXE.is_file(), "full finite launch requires orbit_fast")
    def test_station(self):
        for w in [(), (0,), (1, 2, 4, 8), (0, 3, 1, 3)]:
            r = rx.compile_row(w)
            for x in range(1 << len(w)):
                _, first, outputs = r.read(x)
                v = sum(a*((x >> j) & 1) for j, a in enumerate(w))
                self.assertEqual(first, v)
                self.assertEqual(outputs, tuple((f >> (v%4)) & 1 for f in range(16)))

    @skipUnless(EXE.is_file(), "all-tick comparison requires orbit_fast")
    def test_continuous(self):
        for w, x in [((), 0), ((0, 3, 1), 1), ((1, 2, 4, 8), 13),
                     ((1, 2), 2), ((1, 2), 3)]:
            r = rx.compile_row(w, continuous=True)
            self.assertEqual(len(r.template), 102939+2550*len(w)+3616*sum(w))
            deadline = 65740+1656*len(w)+2376*sum(w)
            self.assertEqual(r.tick+rx.STEP*sum(w), deadline)
            _, tick, outputs = r.read(x)
            v = sum(a*((x >> j) & 1) for j, a in enumerate(w))
            self.assertEqual(tick, r.tick+rx.STEP*v)
            self.assertEqual(outputs, tuple((f >> (v%4)) & 1 for f in range(16)))
            _, matched = first(r.row(x), rx.BELL, deadline, site=rx.LEFT)
            self.assertEqual(matched, tick)
