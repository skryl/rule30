# A recurrent bit at a stationary writer

One bit held east of the head travels out and returns on **every**
visit. Two runs storing opposite bits agree on the whole half-line
through site 3 at ticks 10 and 12. Site 4 still distinguishes them.
At tick 15 the stored bit reappears at site 1. After an ordinary
write the register changes. After a vacancy it stays the same.
Both branches are ready to receive another raw group 54 ticks
after the start of this one.

## The clock and the tag run

Take the [Seam](../seam/README.md) program
`(01, 11, 00, 0001)`. Expand each raw letter b to b010 and add a
final 1000. The first sweep appends 01 for each high raw bit, 00
for each raw group, and 01 for the sentinel. On the next sweep
every populated 01 emits either 0001 or the mark 11. Each 0001
goes behind all the older pending groups. Skipping 01 still leaves
the compulsory 00 to advance the source phase. The sentinel has
no compulsory 00.

The stationary alarm has three equivalent observations. For the
first mark in group i, counting from zero, these are

* the first 01 on sites 0 and 1 at tick 54i+22,
* the first consecutive lows at site 0, starting at 54i+22,
* the first low at an odd tick on site 0, at 54i+23.

With no mark, the tag program cycles through an unbounded number
of further commands on the generated 0001 tape. The finite
encoder here takes the physical clock to a constant high after
the sentinel. All three alarms then stay silent forever.

## Local data and control

Site 2 at the beginning of a frame contains p, the parity of the
number of earlier 0001 writes. The source is at phase 2q where
q is p exclusive-or frame parity. The head uses the same four
eastern sites at each visit. All rows in the table list low site
first.

| Offset | Sites 1 through 4 | Meaning |
| ---: | --- | --- |
| 0 | 0 p 0 1 | Old bit |
| 10 | 0 1 0 !p | Stored beyond the three nearest cells |
| 12 | 0 0 0 !p | All three clear |
| 14 | 0 p 1 p | Return to site 2 |
| 15 | p … | Receipt at site 1 |
| 18 | 0 q 0 1 | Populated slot |
| 18 | 0 p 0 1 | Vacancy |
| 22 | !q 0 1 !q | Populated slot |

At tick 22 site 0 is low exactly for a populated slot. On that
branch sites 2 and 3 contain 01. For an ordinary issue, sites 0
through 3 contain 0001. On the marked branch sites 3 and 4 contain
11. The output is vacant when site 0 is high. These comparisons
use the actual tag commands at their variable indices. The
constant physical cost per group does not count source commands.

The western rail uses three templates. For each digit d write d
then a high tick. Use the blank template for 0, the matching
parity template for 1, and a final 1 for the sentinel.

| Frame | Even ticks |
| --- | --- |
| Blank | `101110100101110100101110100` |
| Populated even | `101110100010110100101110100` |
| Populated odd | `101110101010111111101110100` |

Inverse Rule 30 updates lay these bits into one finite western
patch over an alternating end. The east begins at 616, packed
from site 1 upward. The transfer certificates leave the suffix
above site 15 unrestricted at every tick. The installer uses no
tag simulation or predicted date. The script contains the raw
inputs. It supplies no accumulated phase. The generated 01 is
checked locally at the second-sweep contact. This construction
stores one parity bit and reads each scheduled raw group once.
It does not show storage and later replay of a general FIFO of
generated words.

## Causal test

Reverse just site 2 at tick 18 in a populated frame on a copy of
the actual run. The same subsequent rail now serves the opposite
phase. For arbitrary k and l consider

```
0 1^k 0 1 1^l
0 1^k 1 1 1^l
```

Both variants are tested in group k+2, including the prefix 0.
The first normally signals at tick 54k+130. The second stays
silent. The same one-cell edit at 54k+126 reverses both outcomes,
including permanent rejection on the first input. Neither ordinary
run contains any edit.

## Verification

* [Frame](../../../Rule30/ForwardLoomCycleFrame.lean) assembles the checked
  paths into the recurrent update.
* [Excursion](../../../Rule30/ForwardLoomCycleExcursion.lean) proves the
  agreement through site 3 and the return.
* [Code](../../../Rule30/ForwardLoomCycleCode.lean) gives the fixed ends,
  first alarms and all-time equivalence.
* [Visit](../../../Rule30/ForwardLoomCycleVisit.lean) and
  [Write](../../../Rule30/ForwardLoomCycleWrite.lean) match the local
  contacts to source commands and the next register state.
* [Edit](../../../Rule30/ForwardLoomCycleEdit.lean) and
  [Family](../../../Rule30/ForwardLoomCycleFamily.lean) verify both
  interventions.

Run `python -m research forward_loom_cycle 011011` for two ordinary writes,
two vacancies and a first double low at tick 238. Run
`python -m unittest discover -s tests -p test_forward_loom_cycle.py` for exhaustive small
inputs, suffix changes, delayed alarms and intervention tests.
