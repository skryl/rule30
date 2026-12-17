import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.track.brake.track_brake import preload
from research.track.graft.track_graft import (
    FIRST, LEFT, PROGRAM, START, TARGET, clock, cut, exterior, finite, horizon, install,
    links, member, order, pitch, ports, prepare, replay, reports, seed, site, source,
)
from research.track.signal.track_signal import encode


LOW = "00101000"
HIGH = "01111101"


class GraftTests(unittest.TestCase):
    def test_literals(self):
        text = (REPO_ROOT / "Rule30" / "TrackGraftAlarm.lean").read_text()
        before, after = (int(s, 16) for s in re.findall(r"0x[0-9a-f]+", text))
        self.assertEqual(TARGET, f"{after:0201b}"[::-1])
        self.assertEqual((START, len(TARGET), len(LEFT)), (-131, 201, 101))
        _, raw = sample(install(LOW), [(639, -215, 369), (723, START, 201)], "python")
        self.assertEqual(raw, [f"{before:0369b}"[::-1], TARGET])

    def test_packed_preload(self):
        for t in (0, 1, 5, 31, 135):
            profile = lambda j: int(j == 15)
            self.assertEqual(prepare(t, 491, profile), preload(t, 491))
            cmd = sum(seed(i) << i for i in range(491))
            self.assertEqual(prepare(t, 491, seed), preload(t, 491, cmd))
        for D in (1, 2, 3):
            v, u = exterior(D)
            row = prepare(horizon(D)-84, len(v+u)+202, seed)
            self.assertEqual(row, LEFT[::-1]*2 + v + u)

    def test_disjoint(self):
        self.assertEqual(len(set(FIRST)), 16)
        for y, count in ((False, 40), (True, 76)):
            pins = [p for j in range(5) for p in ports(y, j)]
            self.assertEqual(len(set(pins)), len(pins))
            self.assertEqual(len(pins), count)
            self.assertTrue(all(0 <= r < 5 and 0 <= s < 139 for r, s in pins))
        for D in range(5):
            for n in range(5 << D):
                self.assertEqual(order(D, order(D, n)), n)

    def test_same_geometry(self):
        x = install(LOW)
        self.assertEqual(x.left, LEFT)
        self.assertEqual(x.data[-20*pitch(3):], finite(LOW, 3).data)
        for i in range(len(LOW)):
            y = install(LOW[:i]+str(1-int(LOW[i]))+LOW[i+1:])
            self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
            at = {x.start+j for j, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                  if a != b}
            self.assertEqual(at, {site(3, i//2, 2*(i % 2)+r) for r in (0, 1)})

    def test_start_phase(self):
        for z in (LOW, HIGH):
            phase, tape = 0, encode("0".join(z))
            for _ in range(2):
                for phase, tape in PROGRAM.states(tape, len(tape), phase):
                    pass
            self.assertEqual((phase, tape), (4, encode(z)))

    def test_complete_pairs(self):
        for d in range(3):
            n = 1 << d
            H = 387 + 168*d
            for letters in product("01", repeat=n+1):
                b = letters[-1]
                z = "".join(a+b for a in letters[:-1])
                v = replay(z, extra=20, backend="python")
                self.assertEqual(v.alarms, (H,) if b == "0" else ())
                self.assertEqual(len(v.visits), 2*d+5)
                self.assertEqual(v.visits[-1].tick, H)
                if b == "0":
                    self.assertEqual(v.visits[-1].pops, 80*n+8*z.count("1")-20)
                    self.assertEqual(v.visits[-1].tape, "")
                else:
                    self.assertEqual(v.visits[-1].tape, encode("01"*n))

    def test_mixed_groups(self):
        result = replay(LOW+HIGH, mixed=2, backend="python")
        self.assertIsNone(result.alarms)
        self.assertEqual([len(v.tape) for v in result.visits],
                         [128, 256, 96, 176, 80, 152, 72])
        self.assertEqual(result.visits[-1].pieces, ("", "", "", encode("0")) +
                         (encode("01"),)*4)

    def test_alarm(self):
        a = replay(LOW, backend="python")
        self.assertEqual([v.pops for v in a.visits],
                         [0, 64, 176, 208, 256, 272, 296, 304, 316])
        self.assertEqual(a.alarms, (723,))
        self.assertEqual(reports(install(LOW), 3753, "python"), (723,))
        self.assertEqual(reports(install(HIGH), 3753, "python"), ())

    def test_individual_cuts(self):
        for j in range(8):
            flip, a, b = cut(LOW, j, backend="python")
            self.assertEqual(flip, (clock(j), 726-clock(j)))
            self.assertEqual(a, "1"*(8-j))
            self.assertEqual(b, "1"+"0"*(7-j))
        self.assertEqual(cut(LOW, 7)[0], (639, 87))

    def test_regeneration(self):
        for i, k in product(range(4), repeat=2):
            controls = links(HIGH, i, k, backend="python")
            self.assertEqual(len(controls), 4 if k else 3)
        self.assertEqual(links(HIGH, 0, 1)[2], ((303, 5226), (5185,)))
        x, a = install(HIGH), site(3, 0, 3)
        _, signals = sample(x, [(t, a+q-t, 1) for t, q in
                              ((51, 46), (135, 138), (219, 46), (303, 138))], "python")
        self.assertEqual(signals, list("0011"))

    def test_outside_scope(self):
        for z in ("", "1", "0001", "00000100", "000000"):
            self.assertFalse(member(z))
            with self.assertRaises(ValueError):
                replay(z)
        self.assertEqual(tuple(source("0001", 8))[-1], (196, 0, ""))
        self.assertEqual(reports(install("0001"), 2000, "python"), ())
        states = tuple(source("00000100", 10))
        self.assertEqual(states[6], (336, 4, encode("01")))
        self.assertEqual(states[6][1:], states[10][1:])
        self.assertEqual(reports(install("00000100"), 2000, "python"), (723,))

    @unittest.skipUnless(EXE.is_file(), "optional orbit_fast binary")
    def test_backends(self):
        for z in (LOW, HIGH):
            fast = replay(z)
            slow = replay(z, backend="python")
            self.assertEqual(fast.visits, slow.visits)
            self.assertEqual(fast.alarms, slow.alarms)


if __name__ == "__main__":
    unittest.main()
