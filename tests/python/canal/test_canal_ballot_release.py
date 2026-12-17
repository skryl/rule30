import unittest
from itertools import product

from research.canal.ballot_release.canal_ballot_release import (ALTERNATE, PACKET, PROGRAM, TRIALS, encode,
                                  initial, replay, verify)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT


DATA = tuple(f"{i:03b}" for i in range(8))


class BallotRelease(unittest.TestCase):
    def test_natural_fields(self):
        natural = Row("", 534, LEFT, RIGHT)
        self.assertEqual(len({initial(bits) for bits in DATA}), 8)
        for bits in DATA:
            p, q, c = map(int, bits)
            x = encode(bits)
            self.assertEqual((x[534], x[535], x[542]), (1-p, q, c))
            self.assertEqual([j for j in range(-550, 1200)
                              if j not in (1, 2, 9) and x[533+j] != natural[533+j]],
                             [3, 4, 14])
            a = replay(bits, rounds=56, backend="python")
            self.assertEqual(a.flips, ())
            self.assertEqual([s for _, s in a.commands],
                             [s for _, s in PROGRAM.states(initial(bits), 193)])
            self.assertEqual(a.commands[19][1], "1" if p*q else "01" if c else "0")
            self.assertEqual(a.empty, None if p*q or c else 20)
            self.assertEqual(a.alarm, None if p*q or c else 1685)

    def test_all_trials_and_suffixes(self):
        verify()
        for bits, trial, east in product(DATA, TRIALS, (None, "0", "1", "111000010111010")):
            p, q, c = map(int, bits)
            if trial == "slot" and p*q:
                continue
            with self.subTest(bits=bits, trial=trial, east=east):
                z = replay(bits, trial, backend="python", east=east)
                f = 1-p*q
                a = f ^ (trial == "head")
                h = f*c ^ (trial == "slot")
                self.assertEqual(z.raw[:3], (f, a, h))
                self.assertEqual(z.commands[19], (56, str(1-a)+"1"*h))
                should_fire = {"ordinary": f and not c, "head": p*q,
                               "slot": c, "decision": p*q or c}[trial]
                if should_fire:
                    delay = 13*(p*q*(trial == "decision"))
                    self.assertEqual(z.commands[20], (64, ""))
                    self.assertEqual((z.empty, z.raw[-1], z.launch, z.contact, z.alarm),
                                     (20, 0, 129+delay, 1677+delay, 1685+delay))
                else:
                    self.assertEqual(z.raw[-1], 1)
                    self.assertIsNone(z.alarm)
                    self.assertIsNone(z.contact)
                    self.assertIsNone(z.empty)
                    self.assertIsNone(z.launch)
                if trial == "head" and f*c:
                    self.assertEqual([w for _, w in z.commands[20:27]],
                                     ["11", "101", "010", "10", "001", "01", "1"])

    def test_retained_slot_and_normalization(self):
        for bits in DATA[:6]:
            a = replay(bits, distance=2, east="1011")
            b = replay(bits, "slot", distance=2, east="1011")
            self.assertEqual(a.commands[:19], b.commands[:19])
            self.assertEqual(b.flips, ((56, 1055),))
            self.assertEqual(a.commands[19][1][0], b.commands[19][1][0])
            self.assertEqual(a.raw[1], b.raw[1])
            self.assertNotEqual(a.raw[2], b.raw[2])
            self.assertNotEqual(a.raw[3], b.raw[3])
            self.assertEqual({a.alarm, b.alarm}, {None, 3362})
            if b.alarm:
                self.assertEqual(b.packet, ALTERNATE if bits == "001" else PACKET)

    def test_same_stationary_clock_after_transient(self):
        # The extended head trial rejoins the natural quiet branch by command 26.
        a = replay("001", rounds=19)
        b = replay("001", "head", rounds=19)
        self.assertNotEqual(a.commands[20:26], b.commands[20:26])
        self.assertEqual(a.commands[26:], b.commands[26:])
        self.assertEqual(b.flips, ((53, 511),))
        field = encode("001")
        windows = [(i, -3, 1) for i in range(9500)]
        _, raw = sample(field, windows, "python")
        self.assertEqual(raw[:-13], raw[13:])
        self.assertNotIn("1001", "".join(raw))

    def test_arguments(self):
        for bits in ("", "00", "1010", "x10"):
            with self.assertRaises(ValueError):
                initial(bits)
        with self.assertRaises(ValueError):
            replay("110", trial="slot")
        with self.assertRaises(ValueError):
            replay("100", trial="other")
        with self.assertRaises(ValueError):
            replay("010", rounds=0)


if __name__ == "__main__":
    unittest.main()
