from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.retry.moving_reel_retry import GATE, PERIOD, RAW, READ, REPORT, RESULT, SEND, SOURCE, replay
from research.moving_reel.station.moving_reel_station import literal
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


def outputs(op, raw, width):
    t, n, q = op
    left = q | int(raw[::-1], 2) << n
    extra = max(0, width+2*t-n-len(raw))
    return {_evolve(left | i << (n+len(raw)), t) % (1 << width) for i in range(1 << extra)}


class RetryLocal(TestCase):
    def test_source(self):
        for i in range(8):
            bits = f"{i:03b}"
            v = rule(*map(int, bits))
            self.assertEqual(outputs(SOURCE, literal(bits), 4), {14+v})
            self.assertEqual(outputs(READ, str(v)+"111", 3), {7*v})

    def test_sender_and_receiver(self):
        for state, packet in (("busy", "11100"), ("ready", "01100"), ("quiet", "10110")):
            self.assertEqual(outputs(SEND, RAW[state], 5), {int(packet[::-1], 2)})
            self.assertEqual(outputs(GATE, packet, 3), {int(RESULT[state][::-1], 2)})
        self.assertEqual(outputs(GATE, "10100", 3), {6})
        self.assertEqual(outputs(GATE, "00100", 3), {6})

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("000", source=True, packet=0)
        with self.assertRaises(ValueError):
            replay("001", status=0)
        with self.assertRaises(ValueError):
            replay("111", packet=9)


@skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build native replay and inverse")
class RetryNative(TestCase):
    def test_all_triples(self):
        for i in range(8):
            bits = f"{i:03b}"
            r = replay(bits, east="011", right="10101")
            if rule(*map(int, bits)):
                self.assertEqual(r.packets, ("10110",)*4)
                self.assertEqual(r.events, ())
            else:
                self.assertEqual(r.packets, ("11100", "01100")*2)
                self.assertEqual(r.events, (14511, 41245))

    def test_flip_source(self):
        for v in range(2):
            r = replay("00"+str(v), source=True)
            ordinary = replay("00"+str(1-v))
            self.assertEqual(r.column, ordinary.column)

    def test_independent_status(self):
        self.assertEqual(replay("000", status=0).events, (1144, 27878))
        self.assertEqual(replay("000", status=1).events, (27878,))

    def test_packet_loss(self):
        for k in (0, 1, 2, 3):
            r = replay("000", packet=k)
            self.assertEqual(r.events, tuple(REPORT+PERIOD*i for i in range(1, k, 2)))
            self.assertTrue(all(x == "quiet" for x in r.states[k+1:]))
