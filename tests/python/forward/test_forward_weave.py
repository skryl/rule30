"""Local live-flag and write-cell coincidence on a padded Queue."""
import unittest

from research.forward.wave import forward_wave as wave
from research.forward.weave import forward_weave as weave
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardWeave(unittest.TestCase):
    def test_first_collision_and_delayed_write(self):
        p = Program(("",))
        direct = weave.observe(p, "", 1, single=True)
        batched = weave.observe(p, "", 1)
        for run in (direct, batched):
            weave.validate(p, "", run)
            self.assertEqual(run.alarms, [weave.Test(31091, -39, weave.Live(0, None), 0)])
            self.assertEqual([e.bit for e in run.tests], [1, 1, 0])
        for name in ("eyes", "emissions", "collisions", "events", "tests"):
            self.assertEqual(getattr(direct, name), getattr(batched, name))

    def test_appendants_and_slots(self):
        for tail in words(3):
            for output in words(3):
                for head in ("0", "1"):
                    word = head+tail
                    after = tail+(output if head == "1" else "")
                    cell = weave.Relay(Program(("", output)))
                    for n in range(2 << len(after)):
                        original = weave.Live(1, weave.digit(word, n))
                        msg = wave.Message(payload=original)
                        event = cell.visit(not n % 2, msg)
                        if n == 0:
                            self.assertEqual(event, "open")
                        if n % 2:
                            self.assertEqual(msg.payload,
                                             weave.Live(0, weave.digit(after, n//2)))
                        else:
                            self.assertEqual(original.digit, int(head))
                        self.assertLess(cell.counter, 1 << len(output))

    def test_padding_and_stretches(self):
        # Component check with multiple repeated samples of each broad slot.
        p = Program(("0",))
        for u in words(3):
            for new in (None, 0, 1):
                v = u+("" if new is None else str(new))
                cell = weave.Relay(p)
                first = True
                for n in range(2 << len(v)):
                    for repeat in range(1+(n+1) % 4):
                        signal = weave.Broad(bool(n % 2), weave.digit(u, n))
                        msg = wave.Message(("data", new) if first else None, 0, signal)
                        cell.visit(first, msg)
                        if not first:
                            self.assertEqual(msg.payload,
                                weave.Broad(bool(n % 2), weave.digit(v, n)))
                        first = False

    def test_zero_read(self):
        p = Program(("",))
        direct = weave.observe(p, "0", 2)
        weave.validate(p, "0", direct)
        self.assertEqual(len(direct.opens), 2)
        self.assertTrue(any(x.tag.digit is None and x.bit for x in direct.tests))
        self.assertTrue(any(x.tag.digit == 0 and not x.bit for x in direct.tests))
        self.assertEqual(len(direct.alarms), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for native replay")
    def test_native_empty(self):
        p = Program(("",))
        result = weave.observe(p, "", 2)
        name, hits, tags = weave.verify(result)
        self.assertNotEqual(name, "python")
        self.assertEqual((hits, tags), (5313, 3))
