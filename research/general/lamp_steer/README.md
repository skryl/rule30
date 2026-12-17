# A five-cell alarm for every three-input Boolean function

Choose any of the 256 Boolean functions of three bits. Its program sets
17 cells of a common Rule 30 layout. The three input bits go directly
into sites **189, 191 and 192**. From then on, the row evolves without
edits. On each row, read sites **−7 through −3** from left to right.

**The first occurrence of `10101` means true. A false input stays silent
forever.** The detector has no phase, timer or memory. The evolving word
chooses when to turn. Even with the function fixed, the first hit can
occur on two different ticks.

This is a finite logic family on the [growing steering word](../../quick_library/steer_word/README.md).
Every program uses both a short branch and a long one. Every function
with at least two accepting assignments realizes **both first hit
dates**. There is also a uniform upper bound on the number of rewrites
in this family. The construction establishes neither an unbounded
running time nor a universal source compiler.

## An example with all four outcomes

For odd parity, use opcode `0x96`. The following observations all come
from this same program. Input number a is written in binary with its
low bit on site 189, middle bit on 191 and high bit on 192.

| Input | Sites 79, 84 at tick 319 | Rewrites before final comparison | Decision tick | First `10101` |
| --- | --- | ---: | ---: | ---: |
| 000 | 01 | 36 | 407 | never |
| 001 | 00 | 30 | 341 | 581 |
| 010 | 01 | 36 | 407 | 695 |
| 011 | 01 | 36 | 407 | never |
| 100 | 00 | 30 | 341 | 581 |
| 101 | 01 | 36 | 407 | never |
| 110 | 11 | 29 | 330 | never |
| 111 | 00 | 30 | 341 | 581 |

The two flags describe intermediate cells for the proof. The detector
never consults them. In particular, `01` continues the calculation and
can produce either result.

## What changes in memory

Use the usual steering head at site 19, the 137-cell western background
and the literal word w from site 49 onward. The low bit comes first.
One pass lasts eleven ticks. It compares the low bits with the three
possible trigger conditions

```
w % 32 == 19   or   w % 64 == 37   or   w % 128 == 69
```

and replaces the whole word. For the replacement, prepend ten bits
by setting `x = (w << 10) | 0x2a9`. Apply
`x = x XOR ((x >> 1) OR (x >> 2))` eleven times. This arithmetic describes
the ordinary physical cells. An untriggered pass restores the head one
site farther east. The word gains ten cells per pass and the physical
rightmost one moves eleven sites. Earlier complete words are recoverable
using the [steering inverse](../../../Rule30/QuickLibrarySteerGrowth.lean).

After 29 untriggered passes the word starts at site 78. Its bits 1 and 6
are the two flags. A one on site 79 gives immediate escape. Otherwise a
zero on site 84 gives a turn on the next comparison after one more
rewrite. A one on site 84 continues through seven more rewrites. The
last test then either turns the head or puts it in the permanent escape
class `w % 4 == 2`. The final decision cell is site 46+k on tick 11(k+1),
where k is the number of completed rewrites.

The proof also checks actual causes on **separate** copies of the row at
tick 319. Reverse only site 79 on one copy. The existing
[one-column detector](../../quick_library/steer_signal/README.md) on
that copy eventually fires exactly when site 79 was originally one.
Reverse only site 84 on a fresh copy. That detector eventually fires
exactly when the original followed the long branch. On every input at
least one of these two changes reverses the eventual result. The
unedited calculation and its five-site detector need neither comparison.

## Why the five cells suffice

On every positive run the final low seven bits, read as a number, are
83. For this particular trigger the returning marker is in its westward
mode exactly 142 ticks later, twelve sites west of the last head. It
then travels 19 sites west in 65 ticks. The two cases are

| Rewrites | Head site | Westward marker site | Full western periods | Remaining ticks to first hit | First hit tick |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 30 | 49 | 37 | 1 | 44 | 581 |
| 36 | 55 | 43 | 2 | 27 | 695 |

The proof checks the intervening ticks too, including the transition
into the westward mode. While the background stays intact, none of
its 137 phases contains `10101`. A run that escapes stays on this
background throughout the observation region. Every word of four
bits already occurs on the intact background. Thus any shorter
contiguous pattern ending at or west of site zero fires within 137
ticks on every rejecting input. The five-cell width is minimal for
this class of detectors on this station.

## Encoding and reproduction

The opcode g is the eight-bit truth table. Its bit a gives the requested
answer on input a. Use the fixed 249-bit frame from
[lamp_steer.py](lamp_steer.py) and insert the program field at word bits
133 through 152. The 20-bit field has holes at offsets 7, 9 and 10.
For example the parity field is `0xde144`. Put the raw input in those
holes. The program cells and the rest of the frame are identical on
all eight inputs. An arbitrary finite suffix may begin at word bit 448,
physical site 497.

The compiler reads one field value per function. It supplies no sequence
of comparisons, branch flags or arrival times. The `routes` table in
the proof records which inputs actually reach the long branch. It
appears only in checks of the result, never in the initial row.

Run from the repository root.

```sh
python3 -m research.general.lamp_steer.lamp_steer 0x96 --probes
python3 -m research.general.lamp_steer.lamp_steer --check
python3 -m research.general.lamp_steer.lamp_steer --generate
python3 -m unittest tests.python.general.test_lamp_steer
```

The generator enumerates all 131,072 program fields and their eight
possible inputs, checks which branches occur, and picks a balanced
program for each truth table. The independent physical replay tests
all 2,048 selected inputs against their full word histories and scans
the alarm on every tick. It finds 490 first hits at tick 581 and 534 at
tick 695. Lean proves permanent silence on the other 1,024 inputs.

## Lean proofs

Import [Rule30.LampSteerResult](../../../Rule30/LampSteerResult.lean).
All declarations below are in `Rule30.LampSteer`.

| File | Main results |
| --- | --- |
| [Table](../../../Rule30/LampSteerTable.lean), [Checked](../../../Rule30/LampSteerChecked.lean) | Initial row, ordinary transition checks and both diagnostics for every program and input. |
| [Pins](../../../Rule30/LampSteerPins.lean), [Suffix](../../../Rule30/LampSteerSuffix.lean) | `raw`, `others`, `program_only` and `extend` isolate the initial inputs and prove independence from the high suffix. |
| [Reach](../../../Rule30/LampSteerReach.lean), [Run](../../../Rule30/LampSteerRun.lean) | `passes`, `growth`, `branch`, `decision` and `accepts` lift the checks to physical cells. |
| [Logic](../../../Rule30/LampSteerLogic.lean) | `differentLengths`, `sameResult`, `causal` and `computes` establish branch variation, sensitivity and the one-column readout. |
| [Return](../../../Rule30/LampSteerReturn.lean), [Pattern](../../../Rule30/LampSteerPattern.lean) | `west`, `shortReturn` and `longReturn` force both encounters with the fixed alarm. |
| [Timing](../../../Rule30/LampSteerTiming.lean), [Length](../../../Rule30/LampSteerLength.lean) | `shortClear` and `longClear` exclude earlier hits. `tooShort` proves the width bound. |
| [Result](../../../Rule30/LampSteerResult.lean) | `realizes`, `positive`, `silent`, `bothDates` and `minimal` give the final five-site readout guarantees. |
