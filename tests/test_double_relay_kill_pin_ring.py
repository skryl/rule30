"""Physical return from a FIFO-generated contact through an actual rewritten word."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.kill_pin.double_relay_kill_pin import _code, cycle, logic, start
from research.double_relay.kill_pin_ring.double_relay_kill_pin_ring import (FLASH, PERIOD, Meet, heads, install, intervention,
                                         jobs, normal, program, replay)
from research.double_relay.port_admission.double_relay_port_admission import IDENTITY, LABELS
from research.double_tape_pent.overview.double_tape_pent import RAW, WIDTH, install as pent_install, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


class Local(unittest.TestCase):
    def test_source(self):
        for mask in range(16):
            for d in (0, 1):
                meet = jobs("10", "01", 25, mask, d)[-1]
                self.assertEqual(meet.period, PERIOD)
                self.assertEqual(meet.goal[meet.test[0] ^ d], 0)
                route = logic(mask ^ (15*d))
                for pair, target in zip(LABELS[1:], route):
                    final = _code("10", 23, pair)
                    new = meet.goal[meet.test[final] ^ d]
                    self.assertEqual(new, cycle("10", route)[-1][final])
                    word = start("01", target) if target else ""
                    states = program("01", mask, d).states(start("10", pair), 16)
                    self.assertEqual(list(states)[-1], (0, word))

    def test_spur(self):
        for width, ticks, bits in ((12, 8, 598), (8, 6, 55)):
            for v in range(16):
                for b in (0, 1):
                    data = bits | ((b | 2 | (v << 2)) << width)
                    self.assertEqual(evolve(data, ticks) & 3, b | 2)

    def test_timing_and_validation(self):
        self.assertEqual(intervention("1", 0, "A"), (16277, -301))
        self.assertEqual(intervention("1", 0, "B"), (39698, -301))
        self.assertEqual(intervention("1", 0, "contact"), (156799, -303))
        self.assertEqual(intervention("1", 0, "command"), (156829, -321))
        for args in (("0", "01", 2), ("", "", -1), ("", "", 2, 16), ("", "", 2, 7, 2)):
            with self.assertRaises(ValueError):
                jobs(*args)
        with self.assertRaises(ValueError):
            Meet((0, 1), 9, 0, (0, 2))


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_guard_only(self):
        job = Meet((0, 1, 1, 0, 0), 9, 1, (3, 4))
        lower = tape((job, normal(IDENTITY), normal(IDENTITY)))
        left = -2*PERIOD-1024
        touch = []
        for q in (0, 1):
            original = pent_install(lower, q)
            window = sample(original, [(659, left, -301-left)])[1][0]
            self.assertEqual(window[-2:], f"{q}1")
            touch.append(window[:-2])
        self.assertEqual(*touch)
        # Remove the *entire* eastern remainder. Choose a bit and guard directly.
        for bit, east in ((0, "0"), (1, "1"), (1, "01101"), (0, "1001101")):
            changed = Row(touch[0]+f"{bit}1", left, "0", east)
            q = job.goal[bit ^ job.digit]
            cmd, word, later = sample(changed, [(30, -339, 19),
                                               (PERIOD-659, -2, WIDTH[q]),
                                               (2*PERIOD-659, -2, WIDTH[q])])[1]
            self.assertEqual(packed(cmd), 123171+((bit ^ 1) << 18))
            self.assertEqual((packed(word), packed(later)), (RAW[q], RAW[q]))

    def test_gap_and_alarm(self):
        for k in (0, 9, 77, 513):
            job = Meet((0, 0, 1, 0, 1), k, 1, (1, 3))
            row = pent_install(tape((job, normal(IDENTITY))), 2)
            tests = [(679, -313-2*k, 2*k+4), (679+k, -313-k, 4),
                     (680+k, -330-k, 19), (job.period, -2, WIDTH[1])]
            gap, near, word, mode = sample(row, tests)[1]
            self.assertEqual(gap, "1"+"0"*(2*k+1)+"11")
            self.assertEqual(near, "1011")
            self.assertEqual((packed(word), packed(mode)), (123171, RAW[1]))
            if k == 9:
                ins = Installation(row, 27, 1)
                for flip in ((), ((659, -303),), ((689, -321),)):
                    self.assertEqual(ins.events(ins.end, flips=flip), [(FLASH, 3 if flip else 1)])

    def test_four_separate_interventions(self):
        for flip in (None, "A", "B", "contact", "command"):
            t = replay("1", "0", "11", 22, flip=flip)
            self.assertEqual((t.writes[2], t.writes[5]), (int(flip != "A"), int(flip != "B")))
            self.assertEqual(t.writes[6] ^ t.writes[7], 1)
            self.assertEqual((t.writes[11], t.writes[12]), (t.writes[2], t.writes[5]))
            cmd, = t.commands
            self.assertEqual(cmd.contact, int(flip in ("A", "B", "contact")))
            self.assertEqual(cmd.word, 385315 if flip else 123171)
            self.assertEqual(cmd.issued, 3 if flip else 2)
            self.assertEqual(cmd.returned, 2 if flip else 0)
            self.assertEqual(t.reports, () if flip else (157479, 165286))

    def test_live_and_dead_heads(self):
        base = install("1", "0", "11", 40).row
        for pair in LABELS[1:]:
            self.assertEqual(install("1", "0", pair, 40).row.data[:-82], base.data[:-82])
            run = replay("1", "0", pair, 40)
            found = heads("1", run)+heads("1", run, 1)
            expected = tuple(int(w[0]) if w else None for _, w in
                             program("0").states(start("1", pair), 29))
            self.assertEqual(found, expected + (None,)*(30-len(expected)))
            self.assertEqual(run.commands[0].contact, int(pair != "11"))
            self.assertEqual(bool(run.reports), pair == "11")

    def test_later_round_and_opposite_digit(self):
        for flip in ("contact", "command"):
            run = replay("", "", "01", 33, flip=flip, k=1)
            self.assertEqual(run.reports, (PERIOD*32+FLASH,))
            self.assertEqual([c.word for c in run.commands], [385315, 123171])
        run = replay("", "", "11", 33, digit=1)
        self.assertEqual([(c.contact, c.word) for c in run.commands], [(0, 385315), (1, 123171)])
        self.assertEqual(run.reports, (PERIOD*32+FLASH,))


if __name__ == "__main__":
    unittest.main()
