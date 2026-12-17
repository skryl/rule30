# Finding a Wicket from two sites on the east

Read two stationary adjacent sites **i−1 and i**. Suppose a
[ready Wicket](../../coupler/wicket/README.md) is somewhere from **i−N to i−3**.
Neither its position nor its clock phase goes to the observer. Its
entire eastern continuation is arbitrary.

One fixed test of **N+20 successive readings** identifies the distance
to the Wicket, the wait of zero through ten ticks to its next visit,
and the bit tested there. This holds for every start up to and
including the first low, even when the sample extends past the low.
The test can begin midway through a run.

Use the same test at every tick. Report only when the returned wait
is zero and the bit is low. If the first low is at T, the first
report completes at **T+N+19**. If there is no low, no report ever
occurs. No bound on T is supplied.

## How it works

1. At each visit the ten sites ending at the gate read
   `0001000110` from west to east. This word never occurs in the
   periodic Flare medium. Its last nine bits do. During the following
   ten ticks no copy ends at the gate or anywhere to its west, even
   after release. The proof tracks a surviving piece of the background
   through the first ten ticks of the outgoing wave.
2. Compress each adjacent pair to a ternary symbol. Use 2 for a high
   eastern cell. Otherwise use the western bit. In the high case the
   next eastern bit determines the discarded western bit by negation.
   Rule 30 then reconstructs one more cell west for each additional
   tick of the record. This calculation only reads the finite sample.
3. Across eleven successive starts choose the westernmost occurrence
   of the ten-bit mark in the allowed interval. Exactly one mark
   occurs at this westernmost site. The bit three sites east of it
   at that tick decides release. Other copies farther east do no harm.

This is a finite local observer. Its window grows with the allowed
position uncertainty. It gives no stationary test for an unknown,
unbounded range. It neither supplies an infinitely waiting Wicket nor
makes a moving queue drive one.

## Checks

[Mark](../../../Rule30/CopperGuardStampMark.lean) proves the spatial and
temporal exclusion. [Trit](../../../Rule30/CopperGuardStampTrit.lean) inverts
the pair history. [Find](../../../Rule30/CopperGuardStampFind.lean) locates
the mark. [Alarm](../../../Rule30/CopperGuardStampAlarm.lean) reads the
operand. [Pulse](../../../Rule30/CopperGuardStampPulse.lean) proves exact
first timing, the converse and a single-cell veto on a diagnostic
copy. The veto test starts a fresh window at T, after raising the
low bit. It makes no claim about windows straddling an intervention.

[Replay](copper_guard_stamp.py) uses sites 39 and 40 with N=26.
The AVX-512 runs agree with independent samples at the gate for every
eligible window. Initial suffixes use low bits first after `0101`.

| Gate site | Suffix as integer | First low | First report |
| ---: | ---: | ---: | ---: |
| 14 | 0 | 220 | 265 |
| 27 | 7 | 44 | 89 |
| 14 | 4375 | 2101 | 2146 |

```sh
lake build Rule30.CopperGuardStampPulse
python3 -m research copper_guard_stamp
python3 -m unittest discover -s tests -p test_copper_guard_stamp.py
```
