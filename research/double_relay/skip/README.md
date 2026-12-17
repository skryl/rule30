# A live Y branch can suppress an entire transfer

A fixed [19-label machine](../../../Rule30/DoubleRelaySkip.lean) runs on
arbitrary independent natural inputs X and Y. At the main loop
it divides even Y by two and odd Y by four. The two paths enter
different later strips of the same Rule 30 board.

For every k and X, take Y = 2^(k+1)−1. The ordinary orbit contains
**k ordered writes**. Flip any one of those signs alone. The new
orbit activates exactly the complementary remaining strips and
reverses the fixed detector. [Skip.repeated](../../../Rule30/DoubleRelaySkipRepeated.lean)
locates each write. [Fork.chain](../../../Rule30/DoubleRelaySkipChain.lean)
follows the two live continuations through every remaining level.

## The source instructions

* First drain X. Each positive DECX reverses the probe bit. At
  X zero the two exits either start the main loop directly or
  perform one preliminary Y halving. Thus the main loop starts
  with the original Y if X was even and half rounded down otherwise.
* From X = 0, transfer pairs of Y units into single X units using
  two DECY instructions and one INCX. An incomplete final pair
  distinguishes even from odd by which DECY first sees zero.
* With X = 0 at the end of this drain, even means spin and odd
  means halt. Otherwise a successful DECX and its INCX restore
  select one of two return loops. The even loop pays one INCY
  per DECX. The odd loop pays one INCY per two successful DECX
  and discards a final unpaired unit.
* Both return to the same loop label with X = 0. In particular
  for Y = 4h+2c+b, where b,c are bits and Y ≥ 2, the next Y is
  2h+c when b = 0 and h when b = 1.

[Skip.binary](../../../Rule30/DoubleRelaySkipInput.lean) proves the source
simulation, complete PC and zero-test reports, and agreement with
the spatial alarm, the temporal alarm and the period-11 rhythm.
[Observed.live](../../../Rule30/DoubleRelaySkipSimulation.lean) includes silence
during each positive wait for the next ordinary source instruction.

## The physical branch

The input fields use the [FramePair](../frame_pair/README.md)
format. Each binary literal supplies 1, 2, 4, … copies of a task
or its idle counterpart. The compiler assigns strips to every
canonical Y suffix using input bits and constants. It does not run
the machine, choose the active levels or supply the resulting counts.

Let N be the value of the current suffix and q the actual guarded
head. On entrance the source Y is N when q = 0 and ⌊N/2⌋ otherwise.
For a suffix with at least two bits, b is its low bit. The
[transition](../../../Rule30/DoubleRelaySkipLevel.lean) is

| q | b | This strip | Next Y | Next q |
|---|---|---|---|---|
| 0 | 0 | Drain and pay one per unit | N/2 | 0 |
| 0 | 1 | Drain and pay one per pair | ⌊N/4⌋ | 1 |
| 1 | either | Completely silent | ⌊N/2⌋ | 0 |

The next suffix always starts one bit higher. A division by
four has already paid for the following shift. Its new q silences
the entire intervening strip. On the final one-bit suffix the
active case reaches halt, and the silent case leaves Y = 0 for
the zero exit to spin.

Every frame travels 99 sites west in 143 ticks. Starting at C
immediately west of the rightmost one, read q at C and five
[command pins](../../../Rule30/DoubleRelaySkipTag.lean) at offsets
−18, −40, −62, −84, −106. All five raw bits are independent.
Six calibrated digits preserve q. Four zeros follow. The last
signed two-bit command stores the next q at C−97 on tick 141.
Two ticks later the next guarded head at C−99 receives that exact
bit. [Skip.fired](../../../Rule30/DoubleRelaySkipSwitch.lean) proves both
the ordinary transfer and its one-site reversal.

| Five-bit code as an integer | Interpretation | Last digit |
|---|---|---|
| 0 | Idle | 0 |
| 1 | Main Y debit | 0 |
| 2+b | Choose return loop | 2b |
| 4+b | Credit pair | 0 |
| 6 | Last suffix | 2 |
| 7 | Finish and stop the observer | 0 |
| 8+2b+c | Close a level | 1−b |
| 12 | Positive X turn | 2 |
| 13 | X zero exit | 0 |
| 14, 15 | Preliminary debit, credit | 0 |
| 16+b | Preliminary remainder | 0 |
| 18, 19 | End preliminary section, nonempty or empty Y | 0, 1 |

During credit the temporary head is q XOR b. A credit pair runs
exactly when that head equals b. The last digit at the close
stores the next flag b AND (NOT q). A zero low bit therefore
merges the modes. A one complements them. [Fork.pulses](../../../Rule30/DoubleRelaySkipFork.lean)
distinguishes zero emitted reports for the suppressed strip from
at least 3⌊N/2⌋ for the active one. Reports occur at relative ticks
0, 91, 104, 117, using only the first slots needed by each group.

## Two independent Y readings

[Scan and Register](../../../Rule30/DoubleRelaySkipRead.lean) recover Y before
the end of its strip. Count debit tags up to the first choice or
last-suffix tag, obtaining n. Read b there, using b = 1 for the last
suffix. The opening head selects 2n+b or n. This works even when
the current strip emits no labels and a later sign will be edited.

[Track.readY](../../../Rule30/DoubleRelaySkipMeasure.lean) instead counts
successful DECY reports through the first Y zero. On either live
continuation from a control write, [Fork.amounts](../../../Rule30/DoubleRelaySkipFork.lean)
gives the larger and smaller counts as N and ⌊N/2⌋. This second
method assumes continued evolution without a further edit before
the count finishes. A later edit during a silent strip can change
the next observed debit count.

## What an edit controls

[Skip.intervention](../../../Rule30/DoubleRelaySkipDecision.lean) permits any
positive X turn on arbitrary inputs. The two probe labels have
**identical X and Y** after the turn. Their zero exits choose
different next instructions, one leading into the preliminary
halving. All subsequent frames retain the same strict lower
half-line, including every command pin.

[Skip.write](../../../Rule30/DoubleRelaySkipWrite.lean) addresses the last
arithmetic sign of each full Y level. The ordinary and altered
rows enter the next level with opposite flags and hence different
represented Y values. This intervention changes data. Both later
traces are valid source continuations from their respective opening
values. For an all-ones input every remaining flag stays opposite.
The proof of the edited alarm preserves the earlier site-2 history,
including the pair straddling the intervention.

## Reproduction

```sh
lake build Rule30.DoubleRelaySkipRead
python3 -m unittest discover -s tests -p test_double_relay_skip.py -v
python3 -m research double_relay_skip 1 7
python3 -m research double_relay_skip 1 7 --edit 0
```

An edit index counts positive X turns followed by full Y exits,
starting at zero. For (X,Y) = (1,7) the three signs occur at
(tick,site) = (141,28167), (2286,26682), (2715,26385). Editing the
first turns the initial X zero exit from preliminary halving to
direct entry.

| Level opening | Ordinary Y | Reports | Edited Y | Reports |
|---|---|---|---|---|
| 1430 | 3 | 0 | 7 | 18 |
| 2288 | 3 | 9 | 1 | 0 |
| 2717 | 0 | 0 | 1 | 3 |

The ordinary run emits 31 reports and spins. The edit gives 23
reports and a first 00 at site 2 starting at tick 55368. Editing
either later sign alone gives the same detector date.

For X width a and canonical Y width w, the frame count is
`2^a + 5·2^(w−1) − 1` when w is positive and `2^a + 3` otherwise.
This remains a particular terminating-or-spinning program. The
moving reader is external, the board reserves input-derived
finite strips, and only one guarded bit is propagated between
them. The construction leaves general two-counter control and
unbounded writable storage open.
