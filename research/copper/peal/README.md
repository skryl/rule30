# Peal

[Station](../../../Rule30/CopperPealStation.lean) · [Latch interface](../../../Rule30/CopperPealSource.lean) · [Diagnostic](../../../Rule30/CopperPealEdit.lean)

A fixed Rule 30 station tests three simultaneous inputs. When all are high it generates the exact forty-command [Track latch](../../../Rule30/DoubleRelayBobbinTrackLatchPattern.lean) sequence forever. Each cycle includes a report at a fixed site. For each of the other seven assignments it generates no highs at the output slots and the detector never fires.

## Physical operation

Supply bits A, B and C as their complements at sites 2, 1 and 0. All cases share the same western field with an ultimately periodic tail. The east beyond 2 is arbitrary. For blank east this gives eight finite variants between a common pair of backgrounds. Forty controls repeat on the [returning station](../../moving_reel/station/README.md), independent of the three inputs.

At tick 13,270(j+1), site 0 gives the high bit for command j. On the active orbit this is one at offsets 0, 10, 20 and 34 modulo forty. The entire three-cell register is renewed. It must return in the expected state for the next control to continue the active cycle.

The fixed spatial word at −5043 appears exactly at ticks

    518633 + 530800 n

on the active branch. At exactly the same start times a 4,096-tick vertical word occurs at −948. Either test can run continuously from initialization. Site 0 itself needs a clock to sample the four highs.

Changing site 0 alone at any of the four high slots on a separate run suppresses every later report, with no reset. The opposite change in a quiet execution restores the remaining highs and recurring reports. The ordinary returns require no changes.

## What is still external

The universal eight-phase compiler supplies A, B and C by three authenticated moving observations spaced ten commands apart. The interface proves no false acceptance for any trial, and arbitrarily late accepting trials on halting inputs even with the latch reader's permitted sample losses. Once synchronized, one accepted trial reproduces the entire remaining head sequence on the stationary orbit at the new clock rate.

This station still requires the three samples loaded together. It does not locate a successful trial, bring the moving readings back to the three pins, or authenticate them. The forty-control cycle is programmed in the common west. The input decides whether that cycle continues carrying a pulse.

## Verification

    lake build Rule30.CopperPealEdit
    python3 -m unittest discover -s tests -p test_copper_peal.py
    python3 -m research copper_peal

The tests check all eight inputs for three cycles symbolically and replay the first two full station returns with the native runner. The command-line replay checks one active cycle, including every tick at the sensor. Infinite recurrence and all-time exclusion follow from Lean.
