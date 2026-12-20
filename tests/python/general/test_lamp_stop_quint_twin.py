"""An independent operand, generated instruction and final Boolean alarm."""

import unittest
from unittest.mock import patch

from research.general.lamp_stop import quint
from research.general.lamp_stop import quint_twin as twin
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse_python


class Twin(unittest.TestCase):
    @patch.object(quint, "_inverse", _inverse_python)
    def test_four_inputs_and_sixteen_tables(self):
        for mask in range(16):
            j = 5 - mask
            base = twin.install([twin.Job(mask, 0)], j=j)
            for b in (0, 1):
                for o in (0, 1):
                    with self.subTest(mask=mask, b=b, o=o):
                        job = twin.Job(mask, o)
                        x = twin.install([job], b, j=j)
                        self.assertEqual((x[j-4], x[j-14]), (b, o))
                        self.assertEqual((x.start, x.left, x.right),
                                         (base.start, base.left, base.right))
                        self.assertEqual(sum(i != k for i, k in zip(x.data, base.data,
                                                                    strict=True)), b+o)
                        z = twin.replay([job], b, j=j, east="1011100", backend="python")
                        self.assertEqual(z.inputs, f"{b}{job.table(b, o)}")
                        self.assertEqual(z.operands, str(o))
                        self.assertEqual(z.commands, str(b ^ o))
                        self.assertEqual(z.pairs, str(b + 2*o))

    @patch.object(quint, "_inverse", _inverse_python)
    def test_later_inputs_and_command(self):
        jobs = [twin.parse(s) for s in ("NAND:0", "XOR:1", "KEEP:0", "AND:1")]
        ordinary = twin.replay(jobs, east="110111", j=-5)
        self.assertEqual((ordinary.inputs, ordinary.commands), ("01000", "0001"))
        self.assertEqual(ordinary.pairs, "0302")
        operand, command, live = [twin.replay(jobs, east="110111", j=-5, flip=(1, pin))
                                  for pin in ("operand", "command", "input")]
        self.assertEqual((operand.inputs, command.inputs, live.inputs), ("01111",)*3)
        self.assertEqual((operand.operands, command.operands, live.operands), ("0101",)*3)
        self.assertEqual((operand.pairs, command.pairs, live.pairs), ("0113", "0113", "0213"))
        # At the edit time the sampled pin still has its original value.
        self.assertEqual((operand.commands, command.commands, live.commands),
                         ("0110", "0010", "0110"))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_one_alarm_and_two_interventions(self):
        jobs = tuple(map(twin.parse, ("XOR:1", "XOR:0", "AND:1")))
        on = twin.replay(jobs, alarm=True, scan=True)
        self.assertEqual((on.inputs, on.commands, on.pairs, on.hits),
                         ("0111", "110", "213", (27915,)))
        for pin, before in (("operand", "001"), ("command", "101")):
            off = twin.replay(jobs, alarm=True, scan=True, flip=(0, pin))
            self.assertEqual((off.inputs, off.commands, off.pairs, off.hits),
                             ("0000", before, "002", ()))
            self.assertEqual((off.operands, off.date), ("101", on.date))


if __name__ == "__main__":
    unittest.main()
