"""Unedited ordinary Rule 30 writes two independent sites and reads both back."""
from itertools import product
from unittest import TestCase

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_store as store


class TestStore(TestCase):
    def test_wiring(self):
        base = store.seed("00")
        self.assertEqual(len(base.data), 2862)
        self.assertEqual(base.start, -2861)
        for a, b in product(range(2), repeat=2):
            row = store.seed(f"{a}{b}")
            self.assertEqual(row.data, store._aligned(a, b))
            self.assertEqual([row[j] for j in store.PINS], [a, b])
            changed = {j - 2861 for j in range(2862) if row.data[j] != base.data[j]}
            self.assertEqual(changed, {site for site, value in zip(store.PINS, (a, b)) if value})

    def test_queue_order(self):
        for bits in ("00", "01", "10", "11"):
            _, result = store.read(store.seed(bits))
            self.assertEqual(result, bits)
