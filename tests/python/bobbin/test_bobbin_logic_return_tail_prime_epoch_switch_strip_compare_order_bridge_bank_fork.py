"""Independent checks of a two-way switch and its writable third bit."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork as fork


class StripCompareOrderBridgeBankForkTest(TestCase):
    def test_program(self):
        base = fork.row(0, 0, 0)
        self.assertEqual(base.data, f"{0x2473:017b}"[::-1])
        for q, r, s in fork.TRIPLES:
            row = fork.row(q, r, s)
            expected = [i for i, b in zip((3, 8, 16), (q, r, s)) if b]
            self.assertEqual([i for i in range(-50, 91) if base[i] != row[i]], expected)
            self.assertEqual(row.left+row.right, "00")
        with self.assertRaises(ValueError):
            fork.row(0, -1, 0)
        with self.assertRaises(ValueError):
            fork.program(0, 1, 2)

    def test_pair(self):
        for q in (0, 1):
            sites = fork.pair(q)[1]
            self.assertEqual(sites, fork.pair(q, backend="python")[1])
            self.assertTrue(all(i == (8 if q else 29) for i in sites[33:]))
            self.assertEqual(sites[2:4], (8, 8 if q else 10))

    def test_stabilization(self):
        actual = [fork.chronology(q, r) for q, r in fork.rail.relay.PAIRS]
        self.assertEqual(actual, [519, 507, 506, 484])

    def test_all_instructions(self):
        seen = [set() for _ in range(3)]
        for modes in fork.TRIPLES:
            pins = fork.program(*modes)
            _, record = fork.play(*pins)
            self.assertEqual(record.modes, modes)
            self.assertEqual(fork.play(*pins, backend="python")[1], record)
            repeated = fork.play(*pins, k=4)[1]
            self.assertEqual(repeated.flight.launch, record.flight.launch+64)
            self.assertEqual(repeated.third, record.third)
            self.assertEqual(repeated.latch, record.latch)
            for i, mode in enumerate(modes):
                seen[i].add((mode, record.latch[i]))
        self.assertEqual(seen, [set(fork.rail.relay.PAIRS)]*3)

    def test_separate_launch_flip(self):
        windows = fork.rail.path(32, 400, 522)
        for pins in fork.TRIPLES:
            start = fork.row(*pins)
            _, ordinary = fork.bank.sample(start, windows)
            _, changed = fork.bank.sample(start, windows, flip=windows[0][:2])
            a = fork.rail.read(32, 400, 522, ordinary)
            b = fork.rail.read(32, 400, 522, changed, flipped=True)
            self.assertEqual((a.mask, b.mask), (0, 0))
            self.assertEqual((a.old, b.old), (pins[-1], pins[-1]))
            self.assertEqual((b.sent, b.received, b.new), (1-a.sent, 1-a.received, 1-a.new))
