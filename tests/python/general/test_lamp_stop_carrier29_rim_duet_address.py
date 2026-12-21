import json
from os import environ
from unittest import TestCase, main, skipUnless

from research import REPO_ROOT
from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_address as address
from research.general.orbits.orbits import EXE


class DuetAddress(TestCase):
    def test_taps(self):
        with (REPO_ROOT/"results"/"clocks.json").open() as stream:
            records = json.load(stream)["clocks"]
        self.assertEqual(address.TAPS, tuple(r["site"] for r in records[:len(address.TAPS)]))
        with self.assertRaises(ValueError):
            address.clock("0"*len(address.TAPS))

    def compare(self, lower, program):
        def observe(bit, stamp=False, force=False):
            report = address.observe(bit, lower, program, stamp=stamp, force=force)
            address.check(report, bit, lower, program, stamp=stamp, force=force)
            return report.samples[1:]

        zero = observe("0")
        one = observe("1")
        for x, y in zip(zero, one, strict=True):
            self.assertEqual(x[:-1], y[:-1])
            self.assertNotEqual(x[-1], y[-1])
        self.assertEqual(observe("0", stamp=True), one)
        self.assertEqual(observe("1", force=True), zero)
        self.assertEqual(observe("1", stamp=True, force=True), one)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_write(self):
        for lower in ("", "1", "01", "101"):
            for program in (None, "IN"):
                with self.subTest(lower=lower, program=program):
                    self.compare(lower, program)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and environ.get("RULE30_ADDRESS_FIVE"),
                "set RULE30_ADDRESS_FIVE=1 to prepare and sample the fifth tap")
    def test_fifth(self):
        for program in (None, "IN"):
            self.compare("0011", program)


if __name__ == "__main__":
    main()
