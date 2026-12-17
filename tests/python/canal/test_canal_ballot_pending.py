import unittest
from itertools import product

from research.canal.ballot_pending.canal_ballot_pending import PATCH, PROGRAM, TRIALS, encode, initial, replay, verify
from research.general.rule30.rule30 import Row
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT


DATA = tuple(f"{i:03b}" for i in range(8))


class BallotPending(unittest.TestCase):
    def test_natural_background_and_autonomous_words(self):
        verify()
        natural = Row("", 534, LEFT, RIGHT)
        self.assertEqual(len({initial(b) for b in DATA}), 8)
        for bits in DATA:
            with self.subTest(bits=bits):
                p, q, c = map(int, bits)
                x = encode(bits)
                self.assertEqual([x[533+j] for j in (1, 2, 9)], [1-p, q, c])
                self.assertEqual([i for i in range(-700, 1200)
                                  if i not in (1, 2, 9) and x[533+i] != natural[533+i]],
                                 list(PATCH))
                z = replay(bits, rounds=14, backend="python")
                self.assertEqual(z.flips, ())
                words = [s for _, s in z.commands]
                self.assertEqual(words, [s for _, s in PROGRAM.states(initial(bits), 65)])
                self.assertEqual(words[19], "0" if p*q else "10" if c else "1")
                self.assertEqual(z.empty, 20 if p*q else 23 if c else None)
                self.assertEqual(z.ack, None if p*q or c else 1685)

    def test_head_and_decision_on_all_tails(self):
        for bits, trial, tail in product(DATA, TRIALS, (None, "0", "1", "010011100011")):
            with self.subTest(bits=bits, trial=trial, tail=tail):
                z = replay(bits, trial, backend="python", east=tail)
                p, q, c = map(int, bits)
                head, decision = trial == "head", trial == "decision"
                f = 1-p*q
                slot = c*f
                prior = (f ^ head) * (1-slot)
                self.assertEqual(z.raw, (f, 1-slot, 1-prior))
                self.assertEqual(z.flips, ((53, 511),) if head else
                                 ((64, 519),) if decision else ())
                self.assertEqual(z.commands[19], (53, str(f ^ head)+"0"*slot))
                self.assertEqual(z.commands[20], (64, "1" if prior ^ decision else
                                                   "0" + "1"*(f ^ head) if slot else ""))
                if prior ^ decision:
                    delay = 13*(p*q*decision)
                    self.assertIsNone(z.empty)
                    self.assertEqual((z.launch, z.contact, z.ack),
                                     (129+delay, 1677+delay, 1685+delay))
                else:
                    self.assertEqual(z.empty, (21 if head else 23) if slot else 20)
                    self.assertEqual((z.launch, z.contact, z.ack), (None, None, None))

    def test_late_and_ordinary_share_schedule(self):
        a = replay("010", distance=3, rounds=31)
        b = replay("111", "decision", distance=3, rounds=31, east="1011010001")
        self.assertEqual(a.commands[20:], b.commands[20:])
        self.assertEqual((a.ack, b.ack), (5039, 5052))
        self.assertEqual(b.flips, ((64, 1585),))

    def test_arguments(self):
        for bits in ("", "0", "01", "0x1", "0000"):
            with self.assertRaises(ValueError):
                encode(bits)
        with self.assertRaises(ValueError):
            replay("010", distance=0)
        with self.assertRaises(ValueError):
            replay("010", trial="both")
        with self.assertRaises(ValueError):
            replay("010", rounds=0)


if __name__ == "__main__":
    unittest.main()
