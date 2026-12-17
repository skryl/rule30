# One input bit controls an arbitrarily late Queue alarm

Use cyclic tag rules `(10, 0)`. Write the input as `1 b` followed
by `104 + 2n` zeros, for any n ≥ 0. For each length the two initial
Rule 30 rows differ at **exactly one physical cell**. Both use the same
period-533 western exterior and blank eastern exterior. The receiver
checks `011011011` on sites 0 through 8 at every tick, including tick
zero. It needs neither n nor a start signal.

| Second bit b | Generated tape after the padding | First report | Source |
| --- | --- | --- | --- |
| 0 | 10 | never | regenerates 10 forever |
| 1 | 100 | T + 72 | empties six commands after the padding |

Here `T = 1 + 2^(109+2n)`. The first append of `10` itself takes T
ordinary Rule 30 updates. At the genuine second launch the tap at
site 31 reads the complement of b. The final 72-tick distance to
the report stays constant as n grows.

[PadResult](../../../Rule30/CopperPadResult.lean) gives the contact,
the first positive report and the all-time negative. It proves
equivalence to both the first marked read and eventual queue exhaustion.
The report is keyed to **reading a one at phase one**. It precedes
exhaustion. The [simulation](../../../Rule30/CopperPadSim.lean) uses that
marked-read stopping convention.

## How the delay works

* [Source](../../../Rule30/CopperPadSource.lean) verifies the source outcomes.
  The second read uses an input symbol. A one appends a zero, changing
  the parity of the generated tape. The intervening padding is consumed
  in pairs. Both runs execute the full first append.
* [Clock](../../../Rule30/CopperPadClock.lean) places the literal program
  header `100`, uses a unit-stride Binary clock, and verifies that
  the first command costs exactly T. Both branches have the same
  physical rank-2 tap at the same date. The underlying Binary
  calibration uses the initial word and row.
* [Encoding](../../../Rule30/CopperPadEncode.lean) prepares the inverse of the
  **quiet** target using just the length. It copies b to site
  `31 − T`. Every other site is identical for both choices.
  [Start](../../../Rule30/CopperPadStart.lean) shows why the patch can be
  shared. Moving right at speed one, the entire finite strip needed
  for the sender returns after T − 1 ticks. A stationary receiver
  remains at the origin.
* [Switch](../../../Rule30/CopperPadSwitch.lean) proves that the one changed
  site at T − 1 affects only the required bit on the next row inside
  the sender cone. The two neighbors mask the other immediate effects.
  At T the low branch supplies the [packet](../../../Rule30/CopperPadPlate.lean)
  and the high branch enters a permanent lock. The full half-line
  on the low branch is unnecessary.
* [Past](../../../Rule30/CopperPadPast.lean) excludes the station word on
  every earlier row. The right edge cannot reach site 1 until the
  last 35 ticks before contact. A finite calculation covers the
  remaining rows. [Alarm](../../../Rule30/CopperPadAlarm.lean) proves the exact
  response. In a separate diagnostic copy, restoring the high at
  site 31 on tick T suppresses the expected report. This veto claim
  covers the next 72 ticks only.

## Scope and verification

The time before contact grows without bound, but the encoder reserves a
known opportunity based on length. The second input symbol determines
the answer on this restricted family. The theorem does not handle a
first marked command at an unknown index or general cyclic tag programs.

```sh
lake build Rule30.CopperPadResult
make orbit_fast
python3 -m research copper_pad
python3 -m unittest tests.python.copper.test_copper_pad
```

The smallest T already exceeds 10³² ticks. The native and Python
replays use the exact finite cone from T − 35 through T + 72,
including a separate bit-change diagnostic. The return from the
actual initial patch and infinite silence are Lean results.
