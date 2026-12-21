from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay.bobbin_relay_rail_twin_quartet_transducer import parse
from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor import ENCODE
from research.track.spool.spindle_portal_shade_latch_rotor_circuit import (
    LEFT, RIGHT, SPAN, adder, build, finish, replay,
)
from research.track.spool.spindle_portal_shade_latch_rotor_control import ACTS
from research.track.spool.spindle_portal_shade_latch_rotor_feed_return import prepare
from research.watch_head.feed.watch_head_feed import PRELOAD


def apply(code, q):
    for key in code:
        q = int(ACTS[key].action[q])
    return q


def expected(u, v, c):
    visits = [(0, "AC"[c])]
    digits = ""
    for x, y in zip(u, v, strict=True):
        c, d = divmod(c+int(x)+int(y), 2)
        digits += str(d)
        visits.append((digits.count("1"), "AC"[c]))
    return visits, digits, digits.count("1")+c


class CircuitTest(TestCase):
    def test_record(self):
        base = int(adder("0", "0"), 2)
        for x, y in product(range(2), repeat=2):
            word = adder(str(x), str(y))
            self.assertEqual(len(word), SPAN)
            mask = sum(x << i for i in LEFT)+sum(y << i for i in RIGHT)
            self.assertEqual(int(word, 2), base+mask)
            self.assertEqual(base & mask, 0)

    @skipUnless(PRELOAD.is_file(), "build preload_fast to compare inverse schedules")
    def test_preparation(self):
        for t in (21, 531, 1446):
            self.assertEqual(finish(t, 0, "AP", 230), prepare(t, 0, "AP", 230))

    @skipUnless(PRELOAD.is_file(), "build preload_fast to prepare all fields")
    def test_projection(self):
        def tape(x, y, z, u, v):
            return build(x, y, z, "P", 0x40, u, v, 0, "A", 0x08)
        low = tape(0, 0, 0, "00", "00")
        high = tape(1, 1, 1, "11", "11")
        a, b = low.drive.row, high.drive.row
        self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
        self.assertEqual((len(a.left), a.right), (713, "0"))
        sites = {3, 4, 5, 6, 7, 8, 9, 10, 12, 13}
        sites.update(low.port(k)[1]+j for k in range(2) for j in LEFT+RIGHT)
        changed = {i for i, (x, y) in enumerate(zip(a.data[::-1], b.data[::-1], strict=True))
                   if x != y}
        self.assertEqual(sites, changed)
        self.assertTrue(all(a.data[-1-i] == "0" for i in changed))

    @skipUnless(EXE.is_file() and PRELOAD.is_file(), "build orbit_fast and preload_fast")
    def test_full_addition(self):
        for b, x, y in product(range(2), repeat=3):
            u, v = str(x), str(y)
            machine = build(b, 0, 0, "P", 1 << apply("P", 1), u, v, 1, "AP", 0x55)
            _, visits, digits, frames, answer, nexts = replay(machine, 2)
            w, d, n = expected(u, v, b)
            self.assertEqual((visits, digits), (w, d))
            self.assertEqual(frames[0], ENCODE[1][n])
            self.assertEqual(frames[-1], apply("AP", frames[0]))
            self.assertEqual(answer, (0x55 >> frames[-1]) & 1)
            self.assertEqual(nexts, str(answer)*2)

    @skipUnless(EXE.is_file() and PRELOAD.is_file(), "build orbit_fast and preload_fast")
    def test_chain(self):
        u, v = "1101", "1011"
        machine = build(1, 0, 1, "TP", 1 << apply("TP", 5), u, v, 0, "A", 0x08)
        _, visits, digits, frames, answer, nexts = replay(machine, 3)
        w, d, n = expected(u, v, 1)
        self.assertEqual((visits, digits), (w, d))
        self.assertEqual(frames[0], ENCODE[0][min(n, 3)])
        self.assertEqual(answer, int(frames[-1] == 3))
        self.assertEqual(nexts, str(answer)*3)
        final = digits+str(int(visits[-1][1] == "C"))
        self.assertEqual(int(final[::-1], 2), int(u[::-1], 2)+int(v[::-1], 2)+1)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            build(1, 0, 0, "", 0, "1", "", 0, "", 0)
        with self.assertRaises(ValueError):
            build(1, 0, 0, "", 0, "", "", 0, "", 0, [parse("301442045132")])
