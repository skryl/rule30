"""The native search, Lean kernel and browser share the same packet witnesses."""
import unittest

from research.general.packets.relay import ROOT, machines, loss
from research.general.packets import relay_lean
from research.general.packets import wire_machine_search


class Packets(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.models = machines()

    def test_lean_fixtures(self):
        self.assertEqual((ROOT/"Rule30/PacketTables.lean").read_text(), relay_lean.render())
        table = sum(loss(i) << (3*i) for i in range(64))
        self.assertIn(hex(table), (ROOT/"Rule30/Packet.lean").read_text())

    def test_discovery(self):
        for name, machine in self.models.items():
            win = wire_machine_search.discover("unary" if name == "bit" else name)
            self.assertEqual(win["states"], machine.states)
            self.assertEqual((win["width"], win["ticks"]), (machine.width, machine.ticks))
            expected = {k: [v, list(win["images"][k])] for k, v in win["commands"].items()}
            self.assertEqual(expected, machine.commands)

    def test_all_transitions(self):
        for name, machine in self.models.items():
            with self.subTest(name=name):
                machine.verify()
                reps = machine.programs()
                self.assertEqual(len(reps), dict(nand=4, bit=4, cycle=24, trit=27)[name])
                for image, program in reps.items():
                    for state, final in enumerate(image):
                        trace = list(machine.replay(state, program, right="01111", extra=2))
                        self.assertEqual(trace[-3]["state"], final)
                        for step, sample in enumerate(trace):
                            self.assertEqual(sample["site"], machine.shift*step)
                            self.assertEqual(sample["tick"], machine.ticks*step)
                            self.assertEqual(sample["state"], state)
                            raw = sample["raw"]
                            if len(machine.states) == 3:
                                self.assertEqual(2*int(raw[1])+1-int(raw[12]), state)
                            else:
                                self.assertEqual(int(raw[9]), state)
                            if step < len(program):
                                state = machine.act(program[step], state)
                            else:
                                state = machine.act(next(iter(machine.commands)), state)
        self.assertEqual(len(self.models["trit"].programs()[(0, 1, 1)]), 5)

    def test_reference_cones(self):
        for m in self.models.values():
            ops = list(m.commands)
            row = m.seed(1, ops, right="101")
            record = list(m.replay(1, ops, right="101"))
            # Check the entire first unread packet as well as the live state.
            left, right = m.shift-m.width, m.shift+len(m.states[0])-1
            sites = list(row.cone(left, right, m.ticks))[-1]
            self.assertEqual("".join(map(str, sites)), m.packet(ops[1])+record[1]["raw"])

    def test_divisibility(self):
        m = self.models["trit"]
        for length in range(1, 7):
            for value in range(2**length):
                commands = ["swap01" if c == "1" else "swap12"
                            for c in f"{value:0{length}b}"]
                self.assertEqual(list(m.replay(0, commands))[-1]["state"], value % 3)
