# A programmable two-bit write on the Pitch clock

The two [Socket](../pitch_socket/README.md) input sites now hold a computed
pair at the next visit. One western program works for all four inputs.
Each instruction chooses **any of the 256 maps** from two bits to two
bits. All instructions are fixed at initialization. Ordinary Rule 30
then computes their outputs and uses each as the next operand.

The [eastern transfer](../pitch_logic_east/README.md) supplies the first
pair from literal sites +209 and +219 on the same Pitch clock.
The [two-receipt construction](../pitch_logic_intake/README.md) admits
sites +15 and +54 one at a time. It can also drive all 256 updates
with the first arrival in the rear lane and the second in front.
Adding [a third input at +92](../pitch_logic_intake_triple/README.md)
gives three separate receipts and a single physical column that
displays all 256 three-input Boolean functions.

For example, write NAND into the front lane and retain the rear lane.
On the same program these are the first three writes.

| Initial pair | First | Second | Third |
|---|---|---|---|
| 00 | 10 | 10 | 10 |
| 01 | 11 | 01 | 11 |
| 10 | 10 | 10 | 10 |
| 11 | 01 | 11 | 01 |

## Physical coordinates

Choose R ≥ 2. Each slot lasts D = 20R blocks. Block k starts at tick
39k with local origin −18k. The register carries (b,q), front then rear.
Only the two sites −1 and +2 need to change at initialization. The east
from +5 onward is arbitrary.

| Observation | Tick | Site | Value |
|---|---:|---:|---|
| Front pin | 39k | −18k−1 | b at the slot start, zero otherwise |
| Rear lane at the slot start | 39k | −18k+2 | q |
| Status at the slot start | 39k | −18k+4 | NAND(b,q), initialized high |
| Lamp at local block 5i+2 | 39k+8 | −18k−1 | b AND q for i < 3R |
| Lamp at local block 5i+4 | 39k+8 | −18k−1 | b AND NOT q for i < 3R |

Both lamp columns stay low for 3R ≤ i < 4R. Other lamp positions are
unconstrained. These are the [Pitch](../../penta/pitch/README.md) taps on the same
orbit as the write. No external copy line is used in this register.

For R = 2 the first write appears at tick 1,560 at −721 and −718.
For input 11, the lamp at block 7 (tick 281, site −127) is high. In a
separate causal test, clear only that cell. The first write changes from
01 to 11, and the second from 11 to 01. The rear bit stays high. On
input 10, clearing the high at block 9 leaves the NAND output unchanged
because NAND writes 10 on both 10 and 00. An identity instruction
distinguishes the two cases.

## Construction and checks

An operation index selects three 13-tick commands. The first five
operations [0, 8, 8, 11, 16] pass through the input cells and start
the split lamp columns. Then [10, 11, 17, 8, 16] repeats 3R−1 times,
returning the full register after each group. The quiet part inserts
R−2 copies of [2, 3, 12, 2, 2] followed by ten operations for the
chosen update. The latter depend only on its four outputs, in order
00, 01, 10, 11. The low hexadecimal digit executes first.

The Lean namespace is `Rule30.DrumPitch.Carry.Duplex.Socket.Logic`.

- [Table](../../../Rule30/DrumPitchLogicTable.lean) checks each usable transition
  against a 39-tick path. [Compiler](../../../Rule30/DrumPitchLogicCompiler.lean)
  checks the 1,024 table and input combinations and proves `update`.
- [Slot](../../../Rule30/DrumPitchLogicSlot.lean) proves `runSlot` with the
  complete pin trace, both requested lamp columns and unread commands.
  [Orbit](../../../Rule30/DrumPitchLogicOrbit.lean) supplies `changedSites`,
  `observe`, `writeback` and `nand` for arbitrary slot numbers.
- [Stock](../../../Rule30/DrumPitchLogicStock.lean) proves the lamp values at
  the exact Pitch child addresses and the eventual periodicity of the
  west for eventually periodic programs.
- [Contact](../../../Rule30/DrumPitchLogicContact.lean) treats a separate
  one-cell diagnostic. For 1 ≤ i < 3R, removing the high in group i
  makes the same program act on (0,q) in place of (1,q). The opening
  group i = 0 has different commands and is excluded from this claim.

```sh
make orbit_fast
python -m research drum_pitch_logic --slots 3
python -m research drum_pitch_logic --slots 3 --input 11 --drop 7 --backend scalar
python -m unittest discover -s tests -p test_drum_pitch_logic.py -v
```

The replay reads the command triples and packed recipes from Lean.
It independently evolves exact Rule 30 light cones on a finite prefix
of the installation. It checks every complete command window from
tick zero to the last pin, the 20-cell entry packets, both input
sites, the status light and both lamp columns. The exhaustive test
runs all 256 updates on each of the four inputs at R = 2. A negative
control substitutes the identity instruction where NAND is expected
on input 10. The output alone agrees, while the control check fails.

This register stores two bits. The computation moves 18 cells west
per block. The growing delay and number of pending Pitch messages,
and a stationary halting alarm, remain open.
