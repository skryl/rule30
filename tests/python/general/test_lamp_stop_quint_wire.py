"""A fresh generated instruction bit, its use, and the next instruction."""

import unittest

from research.general.lamp_stop import quint, quint_binary, quint_merge
from research.general.lamp_stop import quint_wire as wire
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Wire(unittest.TestCase):
    def test_raw_pair(self):
        base = wire.patch(0, 0).data
        for b in (0, 1):
            for o in (0, 1):
                x = wire.patch(b, o, left="110100", right="10000111")
                self.assertEqual((x[-4], x[-72]), (b, 1-o))
                self.assertEqual(sum(a != c for a, c in zip(base, x.data)), b+o)
                _, data = sample(x, [(42, -30, 15)], backend="python")
                self.assertEqual(data, [str(b ^ o)+quint._bits(quint_binary.INITIAL[4*b])])

    def test_all_tables(self):
        for mask in range(16):
            program = wire.Job(mask, 0).program()
            self.assertEqual(program, wire.Job(mask, 1).program())
            for b in (0, 1):
                for o in (0, 1):
                    s = quint_binary.ACTIONS[str(b ^ o)][4*b]
                    for op in program:
                        s = quint_merge.ACTIONS[op][s]
                    self.assertEqual(s, 1 if mask >> (2*b+o) & 1 else 3)

    def test_installed_pins(self):
        for b, o in ((1, 1), (0, 0)):
            jobs = [wire.Job(14, o)]
            x = wire.install(jobs, b, j=3)
            self.assertEqual(x.data[-73:], wire.patch(b, o).data)
            self.assertEqual(len(x.data), 14+2296)
            obs = wire.replay(jobs, b, j=3, east="11101", backend="python")
            self.assertEqual(obs.inputs, str(b)*2)
            self.assertEqual(obs.commands, "0")
            self.assertEqual(obs.retained, str(4*b))
            self.assertEqual(obs.accounts, str(4 if b else 1))

    def test_edit_reaches_next_command(self):
        jobs = [wire.parse(job) for job in ("XOR:1", "XOR:0", "AND:0")]
        normal = wire.replay(jobs)
        changed = wire.replay(jobs, flip_command=0)
        self.assertEqual(normal.inputs, "0110")
        self.assertEqual(changed.inputs, "0000")
        self.assertEqual(normal.operands, changed.operands)
        self.assertEqual(normal.operands, "100")
        # The probe observes the command just before the diagnostic edit.
        self.assertEqual((normal.commands, changed.commands), ("111", "100"))
        self.assertEqual((normal.retained, changed.retained), ("044", "000"))
        self.assertEqual((normal.accounts, changed.accounts), ("300", "111"))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_alarm(self):
        jobs = [wire.Job(6, 1)]
        on = wire.replay(jobs, alarm=True, scan=True)
        off = wire.replay(jobs, alarm=True, scan=True, flip_command=0)
        self.assertEqual((on.inputs, on.hits), ("01", (51551,)))
        self.assertEqual((off.inputs, off.hits), ("00", ()))


if __name__ == "__main__":
    unittest.main()
