from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import ENCODE, WORDS
from research.track.spool.spindle_portal_shade_latch_rotor_control import (
    ACTS, LABELS, SLOTS, compile_map, frame, install, replay, rows, slot,
)


class ControlTest(TestCase):
    def test_all_slots(self):
        self.assertEqual(len(set(SLOTS)), 85)
        for swap in (False, True):
            table = tuple(rows(swap))
            for a, b in product(range(8), repeat=2):
                s, n = slot(a, b, swap)
                code = s+"A"*n
                self.assertEqual(sum(ACTS[c].width for c in code), 549)
                self.assertEqual(sum(len(ACTS[c].trace) for c in code), 372)
                bits = table[a] >> (96*b) & ((1 << 96)-1)
                self.assertEqual(bits >> 84, n)
                for j, key in enumerate(s):
                    self.assertEqual(bits >> (3*j) & 7, "APQTR".index(key)+1)
                self.assertEqual(bits >> (3*len(s)) & 7, 0)
                for x in range(8):
                    value = x
                    for key in code:
                        value = int(ACTS[key].action[value])
                    self.assertEqual(value, b if x == a else a if swap and x == b else x)

    def test_raw_slot_cones(self):
        # Place all 680 windows side by side on one real orbit. Each
        # requested 9-cell window is centered on its own 753-cell cone.
        cones = []
        expected = []
        for s, n in SLOTS:
            c = _Compiler()
            code = s+"A"*n
            for key in code:
                op = ACTS[key]
                c.append(op.word, op.width, op.trace[::-1])
            for x in range(8):
                cones.append(f"{c.word:0549b}{WORDS[x]:09b}"+"0"*195)
                for key in code:
                    x = int(ACTS[key].action[x])
                expected.append(f"{WORDS[x]:09b}")
        row = Row("".join(cones), 0, "0", "0")
        _, actual = sample(row, [(372, 753*j+372, 9) for j in range(len(cones))])
        self.assertEqual(list(actual), expected)

    def test_composition(self):
        maps = ("35476102", "54241203", "77777777")
        for data, flag in product(("000", "100", "110", "111"), (0, 1)):
            _, raw = replay(data, flag, maps)
            q = ENCODE[flag][data.count("1")]
            self.assertEqual(raw[0], f"{WORDS[q]:09b}")
            for f, word in zip(maps, raw[1:]):
                q = int(f[q])
                self.assertEqual(word, f"{WORDS[q]:09b}")
            row = install(data, flag, maps)
            self.assertEqual(row.start, 1-290-713*len(data)-4392*len(maps))
            t, x, _ = frame(len(data), len(maps))
            self.assertEqual(x, t+row.start)

    def test_diagnostic(self):
        maps = ("35476102", "54241203", "20561473")
        for data, flag in product(("000", "100", "110", "111"), (0, 1)):
            q = int(maps[0][ENCODE[flag][data.count("1")]])
            _, raw = replay(data, flag, maps, flip=(1, 1-(q & 1)))
            self.assertEqual(raw[1], f"{WORDS[q]:09b}")
            q ^= 4
            for f, word in zip(maps[1:], raw[2:]):
                q = int(f[q])
                self.assertEqual(word, f"{WORDS[q]:09b}")

    def test_full_compiler(self):
        for f in (LABELS, LABELS[::-1], "00000000", "00077177", "02143567",
                  "75316402", "20306436"):
            code = compile_map(f)
            self.assertEqual(sum(ACTS[k].width for k in code), 4392)
            self.assertEqual(sum(len(ACTS[k].trace) for k in code), 2976)
            for x, y in enumerate(f):
                for k in code:
                    x = int(ACTS[k].action[x])
                self.assertEqual(str(x), y)

    def test_invalid(self):
        for f in ("0000", "111X1111", "012345678"):
            with self.assertRaises(ValueError):
                compile_map(f)
        with self.assertRaises(ValueError):
            install("2", 0, ())
        with self.assertRaises(ValueError):
            install("", 2, ())
