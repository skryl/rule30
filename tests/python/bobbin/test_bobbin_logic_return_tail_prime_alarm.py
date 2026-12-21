from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.general.orbits.orbits import EXE, sample


class AlarmTest(TestCase):
    def test_amplifier(self):
        for d in (0, 1, 5, 15):
            for i in range(5):
                self.assertEqual(alarm.release(d, i), 15+5*d+d*(i == 2))
        with self.assertRaises(ValueError):
            alarm.release(-1, 0)

    def test_plan(self):
        p = alarm.compile_formula("x & (~y | z)")
        for i in range(8):
            high = {x for k, x in enumerate("xyz") if i >> k & 1}
            self.assertEqual(not p.check(high), "x" in high and
                             ("y" not in high or "z" in high))
        for atom in "xyz":
            self.assertIn(atom, p.pins)
        base = alarm.station(3)
        for j, site in enumerate(base.sites):
            test = base.load("0"*j+"1"+"0"*(2-j))
            changes = [base.blank.start+k for k, (a, b) in
                       enumerate(zip(base.blank.data, test.data)) if a != b]
            self.assertEqual(changes, [site])
        with self.assertRaises(ValueError):
            base.load("01")

    @skipUnless(EXE.is_file() and alarm.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_alarm(self):
        plan = alarm.compile_formula("x")
        self.assertEqual(plan.pins, ("x", "x", 0, "x", "x"))
        before = alarm.station(5)
        after = alarm.layout(5)
        self.assertEqual(before.cutoff, 162238)
        self.assertEqual(after.cutoff, before.cutoff)
        self.assertEqual(after.sites, before.sites)
        off, on = plan.commands(set()), plan.commands({"x"})
        zero, one = after.load(off), after.load(on)
        changed = [zero.start+i for i, (a, b) in enumerate(zip(zero.data, one.data))
                   if a != b]
        self.assertEqual(changed, [41061, 50647, 69819, 79405])
        self.assertEqual((before.blank.left, before.blank.right), ("0", "0"))
        self.assertEqual((after.blank.left, after.blank.right), ("01", "0"))
        self.assertEqual(before.watch(on)[1], before.cutoff-48)
        self.assertEqual(before.watch(off)[1], before.cutoff+120)
        self.assertEqual(after.watch(on)[1], after.cutoff-48)
        self.assertIsNone(after.watch(off, extra=4096)[1])
        _, high = sample(zero, ((after.cutoff+t, 0, 1) for t in range(4097)))
        self.assertEqual(high, ["1"]*4097)
