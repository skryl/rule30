# A time limit for reusing a count-preserving zero test

A field that transmits the twelve-tick Q clock for long enough loses
the ability to distinguish a live count of zero from one while retaining
both counts. The bound depends only on field width. It applies even
when the field is redesigned for each installation.

| Hypothesis | Lean consequence |
| --- | --- |
| Q arrives in phase for a contiguous interval of length 47w + 22 at ray w | All intervening trit histories have period dividing 12 |
| One exact return of k whole periods with 12k ≥ 47w + 22 | Every Q preload fixes the first w raw bits |
| A count-preserving sensor runs in d ticks and returns k periods during preparation | 12k < 47w + 22 ≤ 94d + 868 |
| A schedule meets the two-placement and timing conditions below for 94m operations | Final elapsed time plus one is at least 2ᵐ times initial elapsed time plus one |

The result limits a particular installation method for the
[branching-program scan](SWEEP.md). Other encodings can change counts,
depend on the following data, or use different clock phases.
The bound leaves open a polynomial-cost implementation of a
growing branching program and L-hardness of explicit prediction.

## Why finite transmission suffices

The [earlier lift proof](../../bobbin/relay/TWENTY_THREE_LIFT.md)
handles unboundedly many exact prewind lengths for one fixed field.
A compiler can instead choose a new field for each finite length.
[The finite theorem](../../../Rule30/ComplexityWindowBound.lean)
uses a single interval starting at any time s, with the same reference
phase as Q at s.

The proof tracks overlapping windows of 22 trits, working back from
the outgoing clock. A candidate window defines a directed edge between
its two length-21 ends. Short forbidden factors exclude some edges.
The rest have two ranks measuring available overlap in opposite
directions. The checker caps these ranks at 34 and 12. Far enough
from both ends the edge must be among 1,969 retained windows.
[One step back](../../../Rule30/ComplexityWindowSpan.lean) costs 47
ticks, including one neighbor needed by the inverse rule. In the
time indexing of the proof, a span starting at s continues at s + 13.

After w steps at least one window remains. The forward pass from Q
uses only 168 windows. Each gives equality of the leading trit and
the trit twelve ticks later. When the input history has period 12,
one such equality forces period 12 on the next ray by the local
recurrence. Induction gives the entire intermediate history.
The [packed certificate](../../../Rule30/ComplexityWindowData.lean)
uses 758 forbidden words, 42,209 witness hints and 2,517 rank entries.
The Lean kernel checks the implications, including overlap and
membership. Hash displacements only suggest slots. Every positive
membership check compares the complete key.

## From returned clocks to a schedule

A [sensor](../../../Rule30/ComplexityWindowSensor.lean) only needs
to work on counts 0 and 1 with the same remaining tape. It returns
the count and a carry equal to the zero test. No final tape equality
is required. A twelve-tick delay converts 1 to 0 while preserving
the old carry. With a fixed field prefix this delay would commute
with the test and force two different carries in one state.
Independently, the raw observations at offsets 6 and 9 must be
reachable by the two inputs. The light cone gives w ≤ 2d + 18.

The [installation hypothesis](../../../Rule30/ComplexityWindowStock.lean)
fixes a w-bit prefix independent of the continuation. At installation
its remaining tape is an r-period preload of any continuation.
After j periods of preparation the remaining tape must again be a
k-period preload of that same continuation, for every continuation.
[Faithfulness of the boundary action](../../../Rule30/ComplexityHistory.lean)
forces k = r + j and transmission of the entire j-period history.
It is insufficient to check this equality on the blank tape alone.

Let aᵢ = 12j be the accumulated age at operation i. Suppose the
next age is at least aᵢ + d + 10. Then aᵢ < 94d + 868 implies
95aᵢ < 94aᵢ₊₁. The [schedule theorem](../../../Rule30/ComplexityWindowSchedule.lean)
allows distinct widths, tapes, durations and preload counts at every
step. [Summing the inequalities](../../../Rule30/ComplexityAges.lean)
gives aᵢ₊₉₄ + 1 ≥ 2(aᵢ + 1). This conclusion depends on the
stated placement and age hypotheses. It gives no general lower
bound on the time required by Rule 30.

## Reproduce the check

```sh
python -m research.general.complexity.window
RULE30_WINDOW=1 python -m unittest tests.python.general.test_complexity_window
LEAN_NUM_THREADS=1 lake build Rule30.ComplexityWindowSchedule
```

[The generator](window.py) reconstructs all five packed tables from
the trit rule. The Lean check uses the stored tables and does not
invoke Python.
