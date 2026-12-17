"""Adjacent raw arithmetic, late independent interventions and FIFO feedback."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.duet.double_relay_duet import (COUNT, GATES, ISSUED, Dual, install, intervention,
                               jobs, previous, replay, update)
from research.double_relay.kill_pin.double_relay_kill_pin import _code, source
from research.double_relay.kill_pin_ring.double_relay_kill_pin_ring import FLASH, PERIOD, heads, normal
from research.double_relay.port_admission.double_relay_port_admission import IDENTITY, LABELS
from research.double_relay.port_fresh.double_relay_port_fresh import start
from research.double_tape_pent.overview.double_tape_pent import RAW, WIDTH, install as pent_install, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


class Local(unittest.TestCase):
    def test_increment_and_alternate_gates(self):
        for z in LABELS[1:]:
            self.assertEqual(previous(update(z)), z)
            self.assertEqual(update(previous(z)), z)
            self.assertEqual(packed(update(z)), (packed(z)+1) % 4)
            for extra in range(64):
                value = packed(z+"1") + 8*extra
                self.assertEqual(evolve(18964 + (value << 26), 16) & 7,
                                 packed(update(z)+"1"))
            for mask, control in enumerate(GATES):
                for extra in range(16):
                    value = packed(z+"1") + 8*extra
                    self.assertEqual(evolve(control + (value << 13), 9) & 3,
                                     2+((mask >> packed(z)) & 1))

    def test_all_restart_tables(self):
        for route in product((None,)+LABELS[1:], repeat=4):
            p = Dual(route)
            if None in route:
                self.assertEqual(p.destination(update(p.choose(0))), 0)
            program = source("01", route)
            for q, goal in enumerate(route, 1):
                z = p.choose(q)
                self.assertEqual(z, LABELS[q])
                self.assertEqual(p.destination(update(z)), _code("01", 0, goal))
                end = list(program.states(start("10", z), 16))[-1]
                self.assertEqual(end, (0, start("01", goal)) if goal else (0, ""))

    def test_timing_and_validation(self):
        self.assertEqual(intervention("10", 1, "A"), (26*PERIOD+659, -301))
        self.assertEqual(intervention("10", 1, "B"), (29*PERIOD+659, -301))
        self.assertEqual(intervention("10", 1, "b"), (48*PERIOD+673, -309))
        self.assertEqual(intervention("10", 1, "v"), (48*PERIOD+689, -319))
        self.assertEqual(jobs("10", "11", 49)[24], jobs("10", "11", 49)[48])
        for args in (("10", "", 1), ("", "", -1), ("", "", 1, ("00",))):
            with self.assertRaises(ValueError):
                jobs(*args)
        with self.assertRaises(ValueError):
            intervention("", 0, "c")
        with self.assertRaises(ValueError):
            update("010")


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_both_guarded_cuts(self):
        job = Dual()
        lower = tape((job, normal(IDENTITY), normal(IDENTITY)))
        left = -2*PERIOD-1024
        cuts = []
        for q in range(1, 5):
            row = pent_install(lower, q)
            a, b = sample(row, [(673, left, -307-left), (689, left, -317-left)])[1]
            self.assertEqual(a[-3:], LABELS[q]+"1")
            self.assertEqual(b[-3:], update(LABELS[q])+"1")
            cuts.append((a[:-3], b[:-3]))
        self.assertEqual(len(set(cuts)), 1)
        for z, east in zip(LABELS[1:], ("1", "0", "11001", "1011100")):
            q = _code("", 0, update(z))
            for t, base, v in ((673, cuts[0][0], z), (689, cuts[0][1], update(z))):
                row = Row(base+v+"1", left, "0", east)
                a, b = sample(row, [(PERIOD-t, -2, WIDTH[q]), (2*PERIOD-t, -2, WIDTH[q])])[1]
                self.assertEqual((packed(a), packed(b)), (RAW[q], RAW[q]))

    def test_successive_writes(self):
        for a, b in product(range(2), repeat=2):
            edits = tuple((0, u) for v, u in ((a, "A"), (b, "B")) if v)
            t = replay("1", "0", "00", 26, edits=edits)
            cut, = t.cuts
            z = f"{a}{b}"
            self.assertEqual((t.writes[2], t.writes[5]), (a, b))
            self.assertEqual(t.writes[6] ^ t.writes[7], 1)
            self.assertEqual((t.writes[11], t.writes[12]), (a, b))
            self.assertEqual((cut.old, cut.new, cut.issued), (z, update(z), ISSUED[update(z)]))
            self.assertEqual((t.writes[22], t.writes[25]), tuple(map(int, update(z))))
            self.assertEqual(t.reports, ())

    def test_rewrite_and_receiver_pins(self):
        for site in "abuv":
            t = replay("1", "0", "00", 26, edits=((0, site),))
            cut, = t.cuts
            self.assertEqual((t.writes[2], t.writes[5]), (0, 0))
            self.assertEqual(cut.old, {"a": "10", "b": "01"}.get(site, "00"))
            new = {"u": "00", "v": "11"}.get(site, update(cut.old))
            self.assertEqual(cut.new, new)
            self.assertEqual((t.writes[22], t.writes[25]), tuple(map(int, new)))

    def test_halt_and_quiet(self):
        route = ("01", None, "10", "00")
        a = install("", "", "11", 18, route)
        b = install("", "", "01", 18, route)
        self.assertEqual(a.row.data[:-82], b.row.data[:-82])
        for z in ("11", "01"):
            t = replay("", "", z, 18, route)
            expected = tuple(q[1][0] for q in list(source("", route).states(start("", z), 14))[:-1])
            self.assertEqual(heads("", t), tuple(map(int, expected)))
            self.assertEqual(t.reports, (16*PERIOD+FLASH, 17*PERIOD+FLASH) if z == "11" else ())

    def test_every_tick_single_pass(self):
        row = pent_install(tape((Dual(), normal(IDENTITY))), 4)
        ins = Installation(row, 27, 1)
        for edits, z in (((), "10"), (((673, -310),), "01"), (((689, -319),), "11")):
            self.assertEqual(ins.events(ins.end, flips=edits), [(FLASH, _code("", 0, z))])

    def test_ordinary_feedback(self):
        t = replay("", "", "10", 38)
        self.assertEqual(COUNT, ("11", "00", "01", "10"))
        self.assertEqual([(a.old, a.new) for a in t.cuts], [("10", "01"), ("01", "11")])
        self.assertEqual((t.writes[34], t.writes[37]), (1, 1))
        for k in (0, 1):
            z = t.cuts[k].old
            q = list(source("", COUNT).states(start("", z), 14))
            self.assertEqual(heads("", t, k), tuple(int(w[0]) for _, w in q[:-1]))


if __name__ == "__main__":
    unittest.main()
