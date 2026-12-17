# A halt routine that writes a permanent delimiter

Every marked cyclic tag program can be compiled so that the first
marked one **writes 0110** to the tape. Two adjacent ones never occur
before this append. They occur on **every subsequent queue**, even
partway through reading the reserved word. Consuming a complete
0110 writes two copies. Arbitrarily long trains of the word eventually
reach the head.

The [Queue](../../compass_queue/overview/README.md) installation stores the compiled
program and input on one unedited Rule 30 orbit. The first flag append
flips a definite cell below the surviving data. Both ones can be
read on the resulting row. At later launches two adjacent ones reach
the head arbitrarily often. The recognition is conditional on genuine
Queue events. The result does not exclude the same readings between
launches or supply an unrestricted local halt detector.

## Compiler

Number the original m phases from zero. Encode every bit b as b000.
The new table has 4m phases. A one triggers the following appendant,
and a zero always produces nothing.

| Phase | Output on one |
| --- | --- |
| 4i with i unmarked | Original rule i with every bit encoded as b000 |
| 4i with i marked | 0110 |
| 4i+1 | 0110 |
| 4i+2 | 0110 |
| 4i+3 | Empty |

Before a mark, every four pops implement exactly one source step.
All auxiliary positions contain zero. An empty input and a source
that drains without a marked one stay silent. No test on the
contents of the surviving suffix is needed to choose the output.

If the first marked source step has index i, numbering from zero,
the first queue containing 11 is at compiled pop count 4i+1. The
queue one pop earlier starts with 1000. After that pop it is 000,
the entire encoded source tail, then 0110. This also holds when the
original marked appendant was empty.

A flag initially starts at a phase divisible by four. Discarding its
leading zero exposes 11 at the front. Consuming the first one writes
a fresh 0110 as the old pair is lost. Consuming the second adds
another. At the end of the packet two flags have been appended.
For a block of n flags the output is 2n consecutive flags. Whatever
was already ahead of this train has finite length and is consumed
first. Any new output goes behind the train. Induction yields
successive runs of 1, 2, 4, 8 and more flags reaching the head.
Ordinary symbols can remain elsewhere in the queue.

## A generated one activates the routine

Use rules 1, empty, empty, empty. Mark phase 1 and start with 1.
The original input one is unmarked. Its output activates the routine.

| Compiled pops | Tape | Adjacent ones |
| ---: | --- | --- |
| 0 | 1000 | no |
| 4 | 1000 | no |
| 5 | 0000110 | yes |
| 8 | 0110 | yes |
| 9 | 110 | yes |
| 12 | 01100110 | yes |
| 20 | 0110011001100110 | yes |

## Physical storage

On Queue, let j be the current address after the pop, u the surviving
tape and k = j + 3 length(u) its old end. Bell's upper gate is not
used. In Queue's base-eight code the body of 0110 is 2484. The
extension increases the strobe index by

```
2484 × 2^k = 621 × 2^(k+2).
```

The cell on tap k+2 therefore complements. Every higher ray agrees
between the pre-extension and post-extension rows in moving
coordinates. All surviving Gray records stay intact.

To inspect the next symbol after an already read prefix u, compare
the actual cell at tap k+1 with the calibration for u followed by
an empty tail. A difference means one. Otherwise a difference at
tap k+2 means zero, and agreement means the end. These comparisons
work on a single row. At the new flag the two ones are reflected
at taps k+4 and k+7 with respective prefixes u0 and u01.
In particular at a later launch whose first two symbols are 11,
only the two taps for the empty and one-bit prefixes are needed
after finding the address.

The physical replay uses a compact empty-header panel to test this
general storage lemma. It reads ordinary Rule 30 cones at period
32, with the two-cell seed 11 at sites 0 and 1 and blank tails.
It compares an empty deck to a flag at address zero. This is a
storage test. The full compiled program uses its own much larger
header.

| Tap | Moving ray | Reference | With flag |
| ---: | ---: | ---: | ---: |
| 1 | −15 | 1 | 1 |
| 2 | −16 | 1 | 0 |
| 4 | −25 | 0 | 1 |
| 7 | −34 | 1 | 0 |

The flag row is at seed age 79,521. References use ages 33, 33,
161 and 1,697 respectively.

## One raw bit after the append

The reader can test for a flag without decoding the extended queue.
Given the old end k, watch for the **first later clearance at k+4**
after the extension. Read the actual cell on tap k+4 at that instant.
A low bit identifies a flag. Every ordinary output, including an
empty one, gives a high bit.

Write s for the survivor's launch index. Its bound is
0 < s ≤ 2^k. The extended launch has index s + 2^k B(v), with v
the appendant. Set a = floor(B(v)/16). Since every body is even,
the extended launch is strictly between a and a+1 multiples of
2^(k+4). The next clearance is the latter multiple, where Rule 30's
tap value equals the parity of a+1. The flag gives a = 155.
Every nonempty ordinary appendant starts with b000, so its body is
36+2b modulo 64 and a is even. An empty appendant has a = 0.

At the front of each aligned four-pop packet the same test uses
the head address in place of k. The second bit is one exactly
for a flag. Growing trains of flags thus give positive tests
at arbitrarily late packet launches. On the compact panel at
address zero the replay sees these first returns.

| Tape | Wait in strobes | Ray | Bit |
| --- | ---: | ---: | ---: |
| Empty | 15 | −25 | 1 |
| 0000 | 11 | −25 | 1 |
| 1000 | 9 | −25 | 1 |
| 0110 | 11 | −25 | 0 |

**What remains external.** The old-end reader identifies a Queue
launch, locates the end after the pop, recognizes the extension
and waits for the first clearance of a growing band. The front
reader uses the launch and an aligned packet address. Neither has
a prescribed read time. A low bit at an unqualified time can be
spurious. The claims about the first flag refer to the first
qualifying command index, not to the earliest raw low on the orbit.

## Verification

* [Code](../../../Rule30/CompassSirenCode.lean), [Syntax](../../../Rule30/CompassSirenSyntax.lean)
  and [Cycle](../../../Rule30/CompassSirenCycle.lean) implement the compiler,
  syntax and all partial packets.
* [Onset](../../../Rule30/CompassSirenOnset.lean) and [Write](../../../Rule30/CompassSirenWrite.lean)
  prove exact onset and permanent detection at every compiled pop.
  [Grow](../../../Rule30/CompassSirenGrow.lean) proves the unbounded train property.
* [Tap](../../../Rule30/CompassSirenTap.lean), [Stored](../../../Rule30/CompassSirenStored.lean)
  and [Visit](../../../Rule30/CompassSirenVisit.lean) implement lower-band
  decoding at recognized Queue events.
* [Contact](../../../Rule30/CompassSirenContact.lean) proves the raw change at
  the actual first append. [Physical](../../../Rule30/CompassSirenPhysical.lean)
  proves both marked reachability equivalences, with a persistent
  stored pair or repeated head pairs at arbitrarily late launches.
* [Next](../../../Rule30/CompassSirenNext.lean) proves the one-bit readout.
  [Blink](../../../Rule30/CompassSirenBlink.lean) proves the recurring head test
  and [Gate](../../../Rule30/CompassSirenGate.lean) the exact first command at
  which the old-end test identifies a flag.

The independent JavaScript check uses packed time columns to verify
the compact physical example and exercises 714 finite source cases.

```sh
lake build Rule30.CompassSirenGate
python3 -m unittest discover -s tests -p 'test_compass_siren.py'
python3 -m research compass_siren --physical --backend avx512
node research/compass/siren/compass_siren.js
```
