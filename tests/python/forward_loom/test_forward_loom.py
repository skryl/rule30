"""Write-once burst control on the unpadded Rule 30 Queue."""

import unittest

from research.forward_loom.overview import forward_loom as loom
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


def signal(u, n, k):
    return loom.Wires(k < len(u) and u[k] == "1", k == len(u), k == n)


class ForwardLoom(unittest.TestCase):
    def test_all_delays(self):
        for u in words(3):
            for a in words(3):
                for n in range(6):
                    for advance in (False, True):
                        gate = loom.Gates(a, advance)
                        end = max(len(u+a), n+int(advance))
                        for k in range(end+1):
                            self.assertFalse(gate.done)
                            self.assertEqual(gate.clock(signal(u, n, k)),
                                             signal(u+a, n+int(advance), k))
                        self.assertTrue(gate.done)

    def test_reject_overwrite(self):
        for b in (False, True):
            cell = loom.Relay()
            cell.sample(loom.Wires(b, False, True), False)
            self.assertEqual(cell.b, b)
            with self.assertRaises(AssertionError):
                cell.sample(loom.Wires(not b, True, True), False)

    def test_empty_just_once(self):
        p = Program(("",))
        full = loom.observe(p, "", 4, single=True)
        batch = loom.observe(p, "", 4)
        for t in (full, batch):
            loom.validate(p, "", t)
            self.assertEqual([x.tick for x in t.tests if x.fires], [492])
            self.assertEqual([x.raw for x in t.tests if x.armed], [1]*8+[0])
        for name in ("eyes", "emissions", "collisions", "probes", "hands", "tests", "visits"):
            self.assertEqual(getattr(full, name), getattr(batch, name))

    def test_generated_mark(self):
        p = Program(("1", "0"))
        direct = loom.observe(p, "1", 4)
        marked = loom.observe(p, "1", 4, mark=1)
        for t in (direct, marked):
            loom.validate(p, "1", t)
            self.assertEqual([t.probes[h.ray].tick for h in t.hands],
                             [22798, 30993, 63763, 129301])
            self.assertEqual([t.probes[h.ray].bit for h in t.hands],
                             [True, True, False, False])
        self.assertEqual([x.tick for x in direct.tests if x.fires], [260372])
        self.assertEqual([x.tick for x in marked.tests if x.fires], [63761])
        self.assertEqual(direct.collisions, marked.collisions)

    def test_initial_words_and_growth(self):
        for word in words(2):
            p = Program(("1",))
            run = loom.observe(p, word, 3)
            loom.validate(p, word, run)
            self.assertEqual(any(t.fires for t in run.tests), "1" not in word)
        p = Program(("11",))
        run = loom.observe(p, "1", 4)
        loom.validate(p, "1", run)
        self.assertTrue(all(run.probes[h.ray].bit for h in run.hands))
        self.assertFalse(any(t.fires for t in run.tests))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for native replay")
    def test_native(self):
        p = Program(("0",))
        run = loom.observe(p, "1", 4)
        loom.validate(p, "1", run)
        self.assertEqual([t.tick for t in run.tests if t.fires], [32339])
        name, a, b = loom.verify(run)
        self.assertNotEqual(name, "python")
        self.assertEqual((a, b), (3992, 12))
