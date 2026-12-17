# What the first sample of each Queue letter can tell us

At site zero of the unshifted Queue, the sample at tick
`−tap(3j+1)` records the next bit of the starting word, up to a
polarity determined by its earlier bits. Call this the *branch sample*
for letter `j`. It cannot tell us whether the word has ended.

[Dense.noFixed and Dense.noTwin](../../../Rule30/TrackQuorumDenseReader.lean)
rule out a halt detector that eventually takes **only branch samples**.
It can have unlimited memory, see every raw measurement through any
fixed cutoff, and then request branch samples adaptively in any order.
The policy must be correct on **all initial Queue words** of the
respective eight-rule table. This includes the inputs supplied by the
universal CM2 compiler and many more. The false positives in the proof
need not be valid CM2 encodings.

This is a sampling obstruction. It leaves open a stationary detector
using additional ticks, and a detector required to work only on compiled
inputs. The [small-state obstruction](../dfa/README.md) covers all
ticks on the compiled inputs through five waiting states.

## The last missing symbol

Let `w` have length `n`. The exact earliest tick at which the complete
site-zero history identifies `w` among arbitrary Queue words is

```
stamp(n) = −tap(3n+2).
```

[Dense.sharp](../../../Rule30/TrackQuorumDenseGuard.lean) proves both directions.
Two different words have a rightmost initial difference on the ray of
index `3k+1` or `3k+2`, where `k` is their first differing letter.
Ending instead of reading a low letter is the later case. Rule 30 sends
that difference one site east every tick. Thus by `stamp(n)` every
other word has disagreed with `w`. There is a divergent extension of
`w` with at most six extra letters that agrees **through every earlier
tick**. It begins with `w ++ [false]`.

[Dense.necessary](../../../Rule30/TrackQuorumDenseReader.lean) shows that every
successful report on `w` must involve at least one *nonbranch* date at
or after `stamp(n)`. The argument works even if the observer can choose
its next request from the entire transcript. Appending a long string
of zeros to the empty tape gives arbitrarily long halting inputs, so
no fixed cutoff on such requests can suffice.

## Why every branch transcript has a false positive

1. [Dense.dense](../../../Rule30/TrackQuorumDense.lean) extends **any** prefix
   to a divergent Queue word. Append zero to three lows to reach a
   multiple of four, then append `10`. The tape end, measured as the
   current phase plus the number of remaining letters, stays at residue
   2 modulo 4. Every appendant length is a multiple of four. The added
   high is read at phase 0 or 4. Each high read at phase 0, 1, 4 or 5
   writes a high at offset 2 or 3. This new high will be read in the
   same set of phases. The nonempty payload is needed for phase 5.
   The tape therefore cannot become empty.
2. [Dense.switch](../../../Rule30/TrackQuorumDenseBranch.lean) proves the exact
   effect of adding a bit. With a prefix of length `j`, appending
   `b` and any suffix XORs the branch sample for `j` with `b` relative
   to the word ending there. It leaves all earlier branch samples
   unchanged. These observations can be made at **any one point** on
   each ray `x = t + tap(3j+1)`.
3. [Dense.stationary](../../../Rule30/TrackQuorumDenseBranch.lean) therefore
   realizes every binary string of length `n` as the first `n` branch
   samples on some divergent input of length at most `n+5`.
4. [Dense.witness](../../../Rule30/TrackQuorumDenseWitness.lean) allows arbitrary
   additional observations at any sites with `t−x < stamp(n)`. To
   imitate a proposed hit on `w`, first append a low letter. Then
   choose successive new letters to imitate all later branch samples
   up to the required depth. Finally use the divergent extension.
   This works for any bounded observation depth and any rule on the
   observations. A sound hit must reach at least the stated depth
   outside the chosen one-sample-per-ray schedule.

## Exact number of histories and memories

[Dense.exact](../../../Rule30/TrackQuorumDenseGuard.lean) compares the complete
site-zero histories through tick `−tap(3n)` inclusive. They agree
exactly when the first `n` letters agree, remembering an early ending.
There are `2^(n+1)−1` possibilities, one for each binary string of
length at most `n`.

[Dense.classes and Dense.optimal](../../../Rule30/TrackQuorumDenseCount.lean)
combine this fact with the [neighbor recovery bound](../cost/README.md).
Any exact predictor of site 1 under arbitrary finite western edits
occupies **exactly** this many distinct states on unedited Queue starts
at tick `1−tap(3n)`, before reading that tick. Two histories in the
same class are literally identical. Histories in different classes
cannot have merged at that date, even with arbitrary fixed output lag.
The count is in terms of input prefix length. It does not bound the
working space needed to implement the transition table.

## Replay

```sh
python -m research track_quorum_dense
python -m unittest discover -s tests -p 'test_track_quorum_dense.py'
```

The source experiment tracks an individual lineage in the literal eight
appendants with small payloads. For the raw Rule 30 checks the replay
uses a separate small Queue table with sole appendant `0`. The header
period makes direct simulation of the universal tables impractical.
Through ticks 15, 25, 34 and 39 the replay finds 1, 3, 7 and 15 distinct
site-zero histories, and all eight three-letter branch transcripts.
The tests also compare the moving-frame implementation with scalar
light cones and exercise sampling away from the stationary column.
