from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_release as release
from research.general.orbits.orbits import EXE


class DuetRelease(TestCase):
    def test_slots(self):
        for n in (0, 1, 15, 126):
            s = "10"*(n//2)+"1"*(n % 2)
            v = release.operand(s, 1)
            self.assertEqual(len(v), 4060)
            self.assertEqual(3416*20+v.count("1"), 16*(4270+2*s.count("1")))
        self.assertEqual(release.operand("", 0), "")
        with self.assertRaises(ValueError):
            release.operand("0"*127, 1)
        with self.assertRaises(ValueError):
            release.operand("", -1)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_zero_delay(self):
        report = release.observe("", 0)
        release.check(report, "")
        self.assertEqual((report.first, report.contact), (6929, 6936))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and environ.get("RULE30_BRIDGE_RELEASE"),
                "set RULE30_BRIDGE_RELEASE=1 for two-million-tick delayed instructions")
    def test_delay(self):
        for bit in "01":
            for edit in (False, True):
                with self.subTest(bit=bit, edit=edit):
                    report = release.observe(bit, edit=edit, scan=not edit)
                    release.check(report, bit, edit=edit)
                    self.assertEqual(report.contact, 1_988_216)
                    if not edit:
                        self.assertEqual(report.first, 1_988_209+928*int(bit))
                    self.assertEqual(report.history.registers[1].high, int(bit) ^ edit)


if __name__ == "__main__":
    main()
