# A persistent two-counter halt bit every 26 ticks

For any finite two-counter table p and state s, define a row x with
[Stream.row](../../../Rule30/TwoReachLatchOrbit.lean). With k starting at zero,
read exactly

    run x (26k) (2 − 12k).

The bit is initially zero. It ever becomes one iff p halts from s.
Once one, it remains one at all subsequent checks, also in the middle
of tests for unrelated paths. The clock and site rule do not depend
on the machine, inputs, source time, clause boundaries or results.
No row is reinstalled. The left input is computable cell by cell
and can be infinite. The readout moves. A second readout below
works on every tick, also on a moving line. Both leave open the
effective finite input and stationary detector in the
[universality contract](../../two/counter/README.md).

## A ten-site pattern on every tick

At every ordinary tick t, look for the word `1000011100` starting at

    −4 − ⌊6t/13⌋.

Read from left to right. No test of t modulo 26 is needed. A hit
occurs iff the machine halts, in which case there are arbitrarily
late hits. This is a fixed word with a prescribed moving origin.

* [Marker.exact](../../../Rule30/TwoFiveLatchMarker.lean) checks all four
  commands and all five packet states. At a turn boundary there are
  at least 26 specified sites. At elapsed tick j from 0 to 12,
  take the overlap between their guaranteed descendants and the ten
  sites being read. Except on state 0 with a false terminal just
  about to execute, some overlapping bit contradicts the word.
  Both exteriors are arbitrary. The finite check runs in the Lean kernel.
* [Series.watch](../../../Rule30/TwoFiveLatchWatch.lean) extends this local
  result to every tick of the infinite input. In particular, the
  false terminal at the end of each stage produces a hit exactly
  when success has been latched.
* [Stream.interval, date, silent and moving](../../../Rule30/TwoReachLatchMarker.lean)
  give positive-length source intervals with silence at every tick
  of every continuing instruction. For cumulative stage length N,
  that stage ends just before tick 26N. Its mandatory marker hits
  at 26(N−1) iff the corresponding source prefix has reached HALT.

For X=1 in the example below, all hits through tick 1351 are at
754, 1040 and 1326. For X=5 there are none. The first hit can
follow the first high raw bit because the detector also waits for
a false terminal. The replay uses an extra dummy test to supply the
last two ticks' left margin. The exclusion proof applies regardless
of those extra cells.

## Input and proof

1. Enumerate [first-halt candidates](../first/README.md) at depth
   h = 0, 1, … for the table size and starting label. Discard waits,
   inconsistent instructions and inconsistent bounds. A candidate
   ending at a label that cannot be HALT is also discarded.
2. Each surviving path gives a conjunction of at most two instruction
   flags per label, two thresholds per register and a final HALT flag.
   Remove padding. Look up each bit separately. Preparing these
   queries requires no execution of p on s and no test of whether an
   entire candidate succeeds.
3. [Each query](../../two/five_maps/README.md) supplies two 19-bit commands.
   The first is 26602 for an internal test or 61660 for a terminal
   one, with the literal in bit 18. The second is 140453. A false
   terminal marker ends each batch, including empty batches. The
   eight-cell packet starts at 178 (state 4). State 3 remembers
   a failed prefix until the next terminal. State 0 absorbs every
   continuation once a full conjunction succeeds.
4. [Series.segment](../../../Rule30/TwoFiveLatchStream.lean) proves the first
   n queries fix the entire half-line from −38n rightward, independent
   of further queries. To obtain the initial cell at −j for j > 0,
   any prefix of at least ⌈j/38⌉ queries suffices. The right exterior
   above site 7 is blank. Light cones transfer the finite gate proof
   to the same infinite orbit at every k. The queried literal is
   itself visible at site −12k−1 before the pair of commands runs.
5. [Stream.endState](../../../Rule30/TwoReachLatchPath.lean) identifies each
   stage boundary. [Stream.stage, halts, permanent and latency](../../../Rule30/TwoReachLatchOrbit.lean)
   give the equivalences for the physical orbit. The namespace is
   `Rule30.Two.Reach.Fast.Stream`.

For M labels let C = 2M² + 2M + 1. If p has reached HALT by source step
H, every check from the following index onward is high.

    (2M + 5) C^M (H+1)(H+2)/2 + H + 1

This upper bound is quadratic in H at fixed M. The exponent in the
label count comes from counting all finite tables. The code generates
compatible prefixes directly.

## Reproduce

```sh
lake build Rule30.TwoReachLatchOrbit
python3 -m research two_reach_stream 1 4
python3 -m research two_reach_stream 5 4
python3 -m unittest discover -s tests -p test_two_reach_stream.py
```

The example repeatedly decrements X and branches to HALT on zero.
The first five stages end at checks 2, 19, 30, 41 and 52. With X=1 the
first high is at check 24, tick 624, site −286. With X=5, through tick
1352 all 53 samples are low. Both traces recover all 52 opcodes from
one unbroken Rule 30 cone. A separate test flips the last literal
of the winning conjunction at tick 598. It suppresses the observed
success through the cut without changing later opcodes. A flip one
pair later cannot erase the win.

The Python replay extends a finite prefix by blank cells beyond
the region needed by these cones. No claim about that finite row
past the last sample is required.
