# Lookout · a fixed receiver with three return states

Set every site i below 107 to Flare's `bit(38+i)`. At sites 107
through 110 put the four bits of **6, 10 or 14**, low bit first.
Every cell farther east is free. Evolve ordinary Rule 30.

After eleven ticks either site 107 is high or the row again satisfies
the whole starting condition. This includes **the entire western
half-row**. The new four bits may differ. No reset command is needed.

The first high on site 107 at a positive multiple of eleven starts
a westbound signal. Exactly **204 ticks later**, a stationary detector
at site 2 finishes its first vertical `00`. One tick after that the
first spatial `0011` appears at sites −2 through 1. Conversely, every
orbit from this family with a detector hit has such a high.
The detector never needs the phase of the eleven-tick cycle.

## What selects a release

At the start of every waiting round, take the three ordinary cells
u, v, w at 111, 112 and 113. The four-bit state selects the test.

| State | Site 107 eleven ticks later |
| --- | --- |
| 6 | u |
| 10 | 0 |
| 14 | NAND(u, v OR w) |

[Control](../../../Rule30/FlareLookoutControl.lean) proves this table on
the full row. The system itself computes the result. The 24
starting cases propagate through [eleven-site bands](../../../Rule30/FlareLookoutRoute.lean).
At each tick both extensions of every allowed word are checked.
The test suite reconstructs the masks independently.

Every first report admits a [single-cell veto](../../../Rule30/FlareLookoutSwitch.lean)
on a diagnostic copy at the beginning of the successful round.
For state 6, invert site 111. For state 14, invert site 109, which
selects state 10. The edit restores the receiver eleven ticks later.
It suppresses the original report and any report less than eleven
ticks after it. It need not suppress a later test.

For the final example below, inverting site 111 at tick 1,848
moves the first double zero from 2,063 to 2,129 in a native
replay. The original and edited runs both end in reports.

## The returning control is one bit

From the **second round onward** the whole gate reduces to the
negation of site **110** at the start of the round. A low releases
the wave and a high rearms the receiver. The startup table above
is needed once. For instance, state 6 at initialization can miss
with a low operand, while state 6 reached after a miss always fires.

[Latch](../../../Rule30/FlareLookoutLatch.lean) proves this by extending
the reachable [band](../../../Rule30/FlareLookoutPin.lean) by one cell.
Each of the first 167 returns on input `0x6491f1526` has a high at
site 110. Return 168 has a low. This is an internal register sampled
at round boundaries. The following output needs no phase information.

## A four-tick detector at the receiver

Read site **108** at every tick, starting at zero. Report the first
`1001` in chronological order. Suppose there are k misses before the
first successful test. The signature begins at 11k+2 and completes
at **11k+5**, 210 ticks before site 2 finishes its report. The
[converse](../../../Rule30/FlareLookoutSmall.lean) recovers k from the first
signature. If there is no release, there is no signature.

In each quiet round the site reads `11100010111`. This periodic
word contains no `1001`, including across a join. A successful
round starts `111001`. The change of the sixth bit completes the
first hit. [Beat](../../../Rule30/FlareLookoutBeat.lean) derives the trace from
the physical route masks and [Flash](../../../Rule30/FlareLookoutFlash.lean)
checks every possible starting tick. All eight triples already occur
in one quiet round. Thus no shorter consecutive word at this site
can avoid all quiet prefixes.

## How much of the row comes back

A return cannot restore an arbitrarily wide patch bit for bit.
From every ready row and after any number of misses, at least one
of sites 107 through 145 differs eleven ticks later.
[Motion](../../../Rule30/FlareLookoutMotion.lean) proves this for arbitrary
eastern data. The bound is sharp. With `0x12236d15e38a` at 107,
low bit first and zeros beyond it, the first 38 sites return
unchanged and site 145 changes.

Each equality test depends on an overlapping 23-cell cone.
[Starting](../../../Rule30/FlareLookoutSeed.lean) with the 11 known cells
to the west, a state and seven arbitrary bits gives 384 prefixes
of length 22. Extend by one bit both ways and retain precisely the
paths whose center returns. [Sweep](../../../Rule30/FlareLookoutSweep.lean)
connects the test to the infinite row. At lengths 37, 38 and 39
there are 164, 64 and zero surviving paths. The [kernel check](../../../Rule30/FlareLookoutProof.lean)
splits the larger reductions into separately verifiable branches.
This rules out a wide *literal* reset in one round. It allows
encoded memory, longer periods and continuously changing data.

## Evidence

The [nine-site calculation](../../../Rule30/FlareLookoutBand.lean) permits
either eastern boundary bit on each tick. The allowed words after
one round [split](../../../Rule30/FlareLookoutSplit.lean) into the same three
return states or the already verified Flare wave at flight phase 21.
[Lookout.allTicks](../../../Rule30/FlareLookoutLoop.lean) proves the equivalence
on the unbounded orbit. It includes initialization and intermediate
ticks. A signal-free run would stay quiet forever.

For these finite replays, write all bits of the given integer starting
at 107 and use zeros to the east. A miss is a full eleven-tick round
that returns to a waiting state.

| Integer | Misses | First release | First 00 ends | First 0011 |
| --- | ---: | ---: | ---: | ---: |
| 14 | 0 | 11 | 215 | 216 |
| 6 | 20 | 231 | 435 | 436 |
| 0x6491f1526 | 168 | 1,859 | 2,063 | 2,064 |

The first two rows differ at only one initial cell, site 110.
The third example has the same four initial cells as the second.
These are finite observations of autonomous runs. There is no proof
here of an infinite waiting example or of unbounded delays under
one choice of periodic exteriors. The open task is to make a live
cyclic tag program control the successive tests and prove that no
ordinary command releases the wave.

```sh
lake build Rule30.FlareLookoutLatch
make orbit_fast
python3 -m research flare_lookout 0x6491f1526
python3 -m unittest discover -s tests -p 'test_flare_lookout.py'
```
