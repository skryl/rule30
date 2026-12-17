# False alarms on the universal eight-phase Queue

The [standard interpreter](../../double_relay_bobbin_track/overview/README.md) uses one
finite Rule 30 patch for each input. These tests leave every patch
unchanged. They rule out several families of physical halt detectors
on that installation.

* Every 10-bit spatial word starting at site 0 and every 10-bit
  temporal word at site 0 occurs on **every input by tick 11,384**.
  This includes arbitrarily large instances of a one-instruction
  loop. Any nonempty fixed predicate on either window gives a false
  report if it listens from the start.
* For any number of predetermined samples, even with arbitrary
  postprocessing, a sound positive report on a CM2 input at entry
  zero requires at least one sample sufficiently far behind the
  right-moving front. The necessary lag grows exponentially with
  the initial register values.
* For delayed or distant receivers, another obstruction applies to
  tests that must sound on at least one value of the current bit
  for each possible observed history. Even two listening dates per
  input letter can suffice to force false reports.

These results leave open a clocked pattern test with sufficiently
deep access and a way to reject the empty queues seen during internal
append searches. They do not provide a physical halt signal.

## How late the first sound report must be

Let lag at site i and tick t mean t−i. Put

```
D = 337769981716463664
R = 126663744351633408
k = floor(log₂(7^data · 11^x · 13^y)).
```

Here data is the fixed interpreter's integer code for the source
program and x,y are the initial registers. For an entry-zero CM2
instance the compiled row and a specific divergent row give identical
readings **everywhere with t−i ≤ D + R·2^k**. The divergent row is
the same compiler running example3 from (0,0,k).
[Half.twin](../../../Rule30/TrackQuorumCM.lean) proves both claims. The
exponent is at least 2·data + 3·x + 3·y.

Consequently, if a time-only path with a finite stencil reports on
this instance, some cell it has used must have larger lag. This also
covers infinite sets of predetermined observations, arbitrary memory
and absolute-time-dependent predicates. For a stationary receiver
at site 0 the date itself must exceed that bound. A monitor which
sees the source program or registers separately has additional
information and falls outside this statement.

The reasoning uses three properties of the actual encoding.

1. The [Queue](../../compass_queue/overview/README.md) header uses eight slots of width W.
   The fixed program has payload length 3,518,437,309,546,496,
   so W ≥ 84,442,495,429,115,915. The strobe period is
   2^(8W+4). With a common prefix of m Queue symbols, the difference
   in the age of two rows is a multiple of 2^(8W+5+3m).
2. [Three.blank](../../../Rule30/TrackLyricThree.lean) bounds the period of
   three more rays for every two additional powers of two.
   [prefixRun](../../../Rule30/TrackQuorumLag.lean) gives equality through
   lag 4W+4+3⌊3m/2⌋. In particular **all** inputs, without even a
   common symbol, agree through lag D.
3. In the first 2^k cells of the compact counter array the
   first-register marker is absent. The interpreter value is odd,
   so its bit-reversed address lies in the second half. The zero
   register marker and initial flag are fixed. [Half.common and
   Half.length](../../../Rule30/TrackQuorumHalf.lean) carry this prefix through
   the ordinary Track framing and Weave expansion. Each cell costs
   at least 28,147,498,744,807,424 Queue symbols.

## Finite witnesses at site 0

Within the smaller region −4W−1 ≤ i−t and i+t+2 ≤ W,
[Header.common](../../../Rule30/TrackQuorumHeader.lean) reduces every actual
reading to a finite reference orbit. At reference tick 0 site 0 is
one, sites 1 through 35 hold 0x4924924d2 in little-endian order, and
every other site is zero. The 35 bits are the Queue encoding of the
first rule 001000000000. Physical site i at date t reads reference
site i+1 at date t+1.

[Scan](../../../Rule30/TrackQuorumScan.lean) proves the packed evolution of
that entire finite row. [Survey](../../../Rule30/TrackQuorumSurvey.lean)
records each spatial or temporal word by setting its bit in a mask.
Every set bit has a corresponding witness. The temporal mask waits
for ten actual samples before admitting a word. A kernel decision
checks that both masks contain every index 0 through 1023.
[Result](../../../Rule30/TrackQuorumResult.lean) transfers these witnesses
to the universal row and gives the false-positive theorems.

Independent [Python replays](track_quorum.py) give the following
latest first occurrences, counting the completion tick for a
temporal word. These exact dates and the additional sites are
simulation results. The Lean theorem at site 0 uses the common
upper bound 11,384.

| Site | Spatial 10 | Temporal 10 | Spatial 12 | Temporal 12 |
| ---: | ---: | ---: | ---: | ---: |
| −26 | 8,479 | 8,664 | 32,891 | 39,576 |
| −3 | 6,072 | 8,811 | 44,987 | 36,666 |
| 0 | 8,059 | 11,384 | 36,624 | 29,435 |
| 1 | 8,790 | 8,570 | 41,147 | 41,996 |
| 32 | 9,507 | 7,755 | 31,650 | 37,127 |

A scan of all 129 sites from −64 through 64 saw every 10-bit word
in both directions at every site by tick 12,453.

## Late tests and sparse sampling

For two distinct Weave words let n be the index of their first
different letter, including a missing letter at the end. The first
physical disagreement lies on exactly one of the two right-moving
rays starting at tap(24n+1) and tap(24n+2). This follows from the
two possible low-bit valuations of the differing Queue tails.
[Taps](../../../Rule30/TrackQuorumTaps.lean) computes the onset and gives
the first date on a fixed column.

At a disagreement the two tapes agree on every observation strictly
east of that ray, including future observations. At a fixed column
they agree on the whole earlier history as well. A test required to
sound on at least one of the two current bit values for each history
cannot leave both words quiet. [Read](../../../Rule30/TrackQuorumRead.lean)
bounds the total number of quiet words of length at least h by 2^h
if the test covers all such disagreements from index h onward. This
counts all lengths together. [Station](../../../Rule30/TrackQuorumStation.lean)
applies the bound at site s after a fixed cutoff C with
C ≤ s+4+24h. Listening just at the two tap crossings per letter is
enough. [Fixed](../../../Rule30/TrackQuorumFixed.lean) turns the finite bound
into false alarms on every sufficiently large looping input and
covers paths with any rational slope from zero up to but excluding one.

For two fixed spacetime samples with different values of site−time,
[Pair](../../../Rule30/TrackQuorumPair.lean) and
[Windows](../../../Rule30/TrackQuorumWindows.lean) give an independent
consequence. After any fixed cutoff, every sufficiently large
looping input exhibits at least three of the four possible pairs.
Hence a nonempty sound test would need to select just one pair.
For adjacent sites 11 is also impossible as a sound signal. For two
consecutive ticks at one site only 00 and 11 survive this particular
restriction. None of the survivors is claimed to work.

## Replay

```sh
lake build Rule30.TrackQuorumResult Rule30.TrackQuorumCM
python3 -m unittest discover -s tests -p 'test_track_quorum.py'
python3 -m research track_quorum --sites -26 -3 0 1 32
python3 -m research track_quorum --width 12 --steps 65000 --sites -26 -3 0 1 32
python3 -m research track_quorum --steps 25000 --sites $(seq -64 64)
```
