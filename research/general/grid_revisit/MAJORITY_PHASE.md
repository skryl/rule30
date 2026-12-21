# A phase register and two independent input cells

A single 1 on a blank row gives a family of registers of every bit
width. Add two fresh cells to a k-bit phase word. For k ≥ 2, **all
2^(k+2) states have distinct histories on the same outer ray** by
tick 2^(k+1). Here ray i means ordinary site t − i at tick t.

The two new operands are ordinary independent cells. Each can change
alone while the rest of the row stays identical. The phase word also
has a physical site for each of its bits. Its intervening sites can
depend on earlier bits, so this proves two freely appended cells at
arbitrary phase width. Repeating the append with independent cells to
arbitrary depth remains open.

## Loading the phase

Call the moving cells of the single-1 orbit X(i,t). They follow

```
X(0,t+1) = X(0,t)
X(1,t+1) = X(1,t) XOR X(0,t)
X(i,t+1) = X(i,t) XOR (X(i−1,t) OR X(i−2,t))    for i ≥ 2
```

For P = 2^j, choose p(j) as the first ray whose value at tick P
differs from its value at zero. The leading 1 reaches ray 2P at
that tick, so a suitable ray exists within 2P. Every earlier ray
repeats after P ticks. The chosen ray flips after P ticks for every
starting time since it sees exactly the same lower neighbors on
both runs. Thus p(j+1) > p(j).

Start at time zero. To insert bit j, advance the spike phase by P
only if p(j) currently shows the wrong bit. All the earlier rays
retain their values. The two alternatives differ in one new cell,
including agreement on the spacers between the pins. A different
old word can give different spacers. Python accepts oldest bit first.
Lean adds a new bit at the head of a list.

| Phase bits | Ray indices of physical pins | Cells including both new inputs |
|---:|---|---:|
| 2 | 1, 3 | 6 |
| 4 | 1, 3, 4, 6 | 9 |
| 8 | 1, 3, 4, 6, 7, 9, 15, 16 | 19 |
| 16 | 1, 3, 4, 6, 7, 9, 15, 16, 24, 25, 27, 29, 34, 36, 37, 39 | 42 |

The proved upper bound is 2^k + 3 cells. These small measured sizes
do not establish a polynomial upper bound.

## Two live operations

Let n = p(k−1), H = X(n) and L = X(n−1), with time shifted by the
loaded phase. Start the next two rays at any bits A and C. Ordinary
ticks implement these updates indefinitely.

```
A' = A XOR (H OR L)
C' = C XOR (A OR H)
```

The lower phase keeps evolving independently of A and C. A difference
on C after any number of ticks is already a raw physical distinction.
To see why no two starting states coincide forever there, take the
difference of consecutive C values. This recovers the signal A OR H.

* A long initial run of zeros on H forces a triangular region of
  zero cells back to the initial row. Its position therefore fixes
  the origin of the phase.
* For any initial A at phase zero, A OR H must eventually be low.
  Assuming it never goes low forces H to toggle exactly when L is
  high. The XOR of A, its half-period translate, and H would then
  alternate every tick and yet flip after an even half-period.
* If two phases give equal signals, bringing each to its own phase
  origin either exposes the long blank run or leaves identical
  states through A. The second case would produce a shorter period
  of A OR H. A zero in that signal would then recur at a tick with
  H complemented, which is impossible. Once the phase is fixed, one
  tick with H low identifies A. The initial C is directly visible.

## A handoff to further computation

For any two proposed distinct words of the same width, a **common**
137- or 138-cell continuation turns them into opposite M0 and M1
registers at a common date by tick 2^(k+1) + 85. The continuation is
prepared for that pair. It can be followed by any common program.

The receiver uses the first differing boundary trit. At the cut,
trit 2 means the nearer cell is high. Trit 1 means only the other
cell is high. Trit 0 means both are low. Earlier agreeing trits
determine how to initialize the continuation so it is ready when
the difference arrives.

For example, the two states below first differ at the cut after
30 ticks. They use 19 cells for eight phase bits and two additional
operands. A shared 138-cell continuation emits M1 and M0 respectively
at tick 115.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_phase 0101111011 0000100111
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_phase.py'
```

This is pairwise separation. It does not yet provide a reader for
any chosen bit of an unknown full word, recurrent queue operations
or a stationary halt detector.

## Why a fixed-length transient shift is difficult

A complementary obstruction applies to an isolated temporal symbol.
Consider two inputs identical before a block of length L, followed by
a periodic suffix of period p on each run. Their phases may differ.
For an initially identical strip of width w ≥ 2, the first difference
cannot cross in fewer than floor(w/2) ticks. Once the suffix begins,
the strip repeats after p·2^w ticks. If an output difference disappears
and the next p·2^w ticks all agree, the difference must have occurred
before that suffix began. Together these bounds require w < 2L.

This excludes arbitrarily wide transfer of a fixed-length transient
under arbitrary periodic padding. Changes to the padding itself,
long-lived differences and growing symbols remain possible.
The phase register uses long-lived differences.

## Lean proofs

The positive results are in `Rule30.Grid.Revisit.Majority.Trail.Phase`.

* [Clock](../../../Rule30/GridRevisitMajorityTrailPhase.lean),
  [code](../../../Rule30/GridRevisitMajorityTrailPhaseCode.lean)
  and [read](../../../Rule30/GridRevisitMajorityTrailPhaseRead.lean)
  prove the pin construction and distinction on the last phase ray.
* [Receiver](../../../Rule30/GridRevisitMajorityTrailPhaseDrive.lean),
  [OR](../../../Rule30/GridRevisitMajorityTrailPhaseGate.lean)
  and [first input](../../../Rule30/GridRevisitMajorityTrailPhaseRaw.lean)
  establish the common continuation and the first raw extension.
* [Blank region](../../../Rule30/GridRevisitMajorityTrailPhaseBlank.lean),
  [switch](../../../Rule30/GridRevisitMajorityTrailPhaseSwitch.lean) and
  [orbit](../../../Rule30/GridRevisitMajorityTrailPhaseOrbit.lean) prove
  that the live OR still distinguishes the phases.
* [Second input](../../../Rule30/GridRevisitMajorityTrailPhaseTwin.lean)
  and [ordinary row](../../../Rule30/GridRevisitMajorityTrailPhaseRow.lean)
  contain `direct`, `pins`, `unchanged`, `blank_ends` and `physical`.
* [Propagation](../../../Rule30/GridRevisitMajorityTrailLag.lean),
  [period](../../../Rule30/GridRevisitMajorityTrailContract.lean) and
  [isolated symbols](../../../Rule30/GridRevisitMajorityTrailIsolated.lean)
  give the separate `Trail.Window.noQueue` result.
