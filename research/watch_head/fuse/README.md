# A written decision controls a permanent change

Every 240 ticks a fixed station receives a new pair of independently
encoded bits D and U. It computes an implication at site −13. Thirteen
ticks later a nine-cell alarm at sites −6 through 2 reports exactly
when **both bits were one**. The first report can be arbitrarily late.
The same test watches continuously and needs no clock or earlier rows.

The alarm word is `000101011`. The first jointly enabled pair breaks
the 15-tick return of a physical register. The register keeps alternating
on every return for the rest of the orbit. If no pair is enabled, every
cell returns to its old value after fifteen ticks shifted fifteen sites
to the right, and the alarm word never occurs anywhere.

The program and data are finite tracks. For cyclic tag systems this
detects a marked event during **the first pass over the original input**.
The circuit does not yet create a new pass from generated appendants.
There is a further distinction between the fixed station and a freely
located detector. On positive inputs the first occurrence of the same
word **somewhere** is always at tick 15. Only the fixed station has
unbounded first-hit times.

## A fixed-site run

Number records from zero. Take `D = 0101` and `U = 1011`. Write
T for 240 times the record number.

| T | At T, sites −15…−11 | At T+1, sites −14…−12 | At T+2, site −13 | At T+15, sites −6…2 |
|---:|---|---|---|---|
| 0 | 11110 | 000 | 0 | 111000111 |
| 240 | 10100 | 011 | 1 | 000011101 |
| 480 | 11110 | 000 | 0 | 111000111 |
| 720 | 11100 | 001 | 1 | **000101011** |

At T the five sites read `1 U 1 (NOT D) 0`. One ordinary Rule 30
tick produces `0 (NOT U) D`. The second tick writes

```text
B = (NOT U) OR D
```

The entire output thirteen ticks later is a function of just U and
that written B.

| U | B | Output |
|---:|---:|---|
| 0 | 0 | 001111001 |
| 0 | 1 | 000011101 |
| 1 | 0 | 111000111 |
| 1 | 1 | 000101011 |

The first row of this table requires a diagnostic replacement.
[The gate proof](../../../Rule30/WatchHeadFuseGate.lean) allows either value
to be placed at site −13 at T+2 while leaving all other cells untouched.
When U is one, changing this one result reverses the alarm decision.
The ordinary runs use no replacements.

These identities apply at every visit through the first alarm. They
also apply forever on a completely silent input. A trip can change
later records. No interpretation of the remaining tape after a trip
is required.

## Why the alarm works

In coordinates moving right with the line, ray j is physical site
`j+t` at tick t. One update is

```text
H(x)[j] = x[j] XOR (x[j+1] OR x[j+2]).
```

Record i starts at site `−223−240i`. Bits are packed with the low bit
at this site. The record uses a common 170-bit field, a 40-bit U
field and a 30-bit D field. Both infinite backgrounds repeat record
00. [The installer](../../../Rule30/WatchHeadFuseInstall.lean) checks a finite
patch between the same two periods for every input.

[The tile certificate](../../../Rule30/WatchHeadFuse.lean) computes fifteen
ordinary updates in Lean's kernel. Any following record supplies
the needed upper cells because the first 170 bits are common. A
record other than 11 returns exactly. For 11 the difference from the
initial word is `0x6f3` shifted left by 198. The highest difference is
at offset 208. The two independent fields first met at this very
register on tick two.

For the first 11 at index i, let r be its target ray `−15−240i`.
Every higher ray returns every fifteen ticks. The register at r
therefore receives the same control history each period. Since it
changed on the first period, its values fifteen ticks apart are
[opposite forever](../../../Rule30/WatchHeadFuseClock.lean). Records still
farther left cannot affect this fact.

The nine-bit detector also reads six rays below r. A
[three-record check](../../../Rule30/WatchHeadFusePort.lean) proves those
rays return by tick 240 when the two earlier records are ordinary.
This restores the needed sites at every later visit as long as
no preceding pair tripped. The independent
[alarm proof](../../../Rule30/WatchHeadFuseSignal.lean) rules out **all**
earlier ticks, including the intervals between visits. The first
report for record i is exactly `240i+15`.

A second word, `01100001000100`, starts at site zero at that same
first-report tick and never earlier there. Both words are absent
everywhere through tick 14. Both appear on the first return of any
activated record. [The nine-bit comparison](../../../Rule30/WatchHeadFusePulse.lean)
relates the freely located and stationary tests.

## Relation to a source program

For a marked cyclic tag table put one bit in the D field of each
initial record. It is one exactly at the designated phase of the
program. The U field stores the corresponding original tape bit.
[The pass theorem](../../../Rule30/WatchHeadFusePass.lean) proves that the
station eventually reports exactly when a designated instruction reads
a one before all original symbols have been consumed. It also proves
the exact first-report time from the first such source step, for
arbitrary appendants. The appendants are irrelevant to that first
pass. For a tape of n zeros followed by one and an always enabled
control, the first alarm is at tick `240n+15`.

This machine has an input-length bound on successful executions.
Its value for the general problem is the exact, permanently changing
output register and a continuous alarm under an arbitrarily long
sequence of silent commands. A second pass must supply fresh decisions
from data made during the computation.

## Verification

Import `Rule30.WatchHeadFusePulse` for the full Lean development.
All results are under `Rule30.HeadFuse`. The replay checks the
15-bit temporal-column transitions and then samples actual unedited
light cones with the independent orbit runner. Optional one-bit
diagnostics use separate copies. The longer test compares 65 records,
first reporting at tick 15,375 in one run and remaining silent
through the sampled interval in the other. The silence proof is
independent of this finite replay.

```sh
make orbit_fast
python3 -m research watch_head_fuse --diagnostic
python3 -m unittest discover -s tests -p 'test_watch_head_fuse.py'
```
