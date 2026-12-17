# A generated Bobbin digit controls an unbounded sequence of later reads

One high position in the ordinary [Bobbin FIFO](../../forward_loom_bobbin/fifo/README.md)
alternates between residues 1 and 2. Each sweep writes a new high and
a later sweep consumes that high. The final write gives a 3 or a 4.
These have very different futures. The appendant of the 3 has no
highs, while that of the 4 has two.

A moving Rule 30 bit follows these writes and rereads through arbitrarily
many sweeps of a compressed depth family. An independent field can veto
the result. The only alarm is **0011 at sites −2 through 1**, on any
tick. No queue reader or clock is used to detect it.

## Source

Use the [substitution](../../forward_loom_bobbin/depth/README.md) H(0) = 0 and
H(3) = 333033. The arguments are two natural numbers i,j and a bit b.
After two initial sweeps the FIFO has write phase zero and the form

    H^(i+1)(3333)   H^j(33300003333)   D   H^j(333)

D is 2 on input 0 and 1 on input 1. To load this FIFO, write each
digit as six ordinary X/Y records from the following table. Finish
with XXXX and a single zero.

| Digit | Records |
|---|---|
| 0 | XXXYXX |
| 3 | XYXXXX |
| 2 | YXXXXX |
| 1 | XXXXYX |

When both exponents are positive a sweep removes one H from each
block. D is read at write phase zero. A 1 appends a 2 and a 2 appends
a 1. The two guard blocks meet D at phase two when their depth reaches
zero and the left block is still positive. This reads D as follows.

| D | Actual appendant | Generated digit | Subsequent appendant |
|---|---|---|---|
| 2 | 01000 | 3 | 0 |
| 1 | 00100 | 4 | 00110 |

The guard has just written 3333. A 3 completes a neutral run of five
3s. Those all disappear and the remaining left operand peels to
completion. A 4 leaves a permanently surviving word. If the left side
finishes too early, both possible digits survive. These claims include
the simultaneous base case and differences of one or two levels,
where treating the suffix alone as a survivor would be insufficient.

**Exhaustion is equivalent to j ≤ i and b = j modulo two.** Neither
the source records nor the physical encoding evaluate this condition.

## Physical writes and edits

Use the [selector race](../../compass_growth/counter_race_select/README.md) on
amounts i+1 and j+1 with input bit 1−b. The finite patch has the fixed
period-143 left exterior and blank right exterior. Negative sites depend
only on i. Nonnegative sites depend only on j,b. Changing b moves
one Y in the source and changes one physical input site.

At generation n, from 0 through min(i,j), set

    T = 26(n+1)
    P = 13 + 105·26(j+2) − T

At T the three physical sites ending at P are 100 for a 1 and 101 for
a 2. At T+1 the complement is written at P−1. At each of the next
25 ticks it moves one site left. On the last pass n=j the output
encodes the new digit by 0 for 3 and 1 for 4. The reread at T+26
is the literal release cell. For j ≤ i the low value sends the
alarm, with first hit at 5434(j+2)+26. A high value stays silent.
For j > i the independent lower front blocks reporting.

The correspondence also covers different continuations. Take any
reached write and any of the 26 ticks from write through reread.
Keep the entire physical row strictly west of the transported bit.
Supply **either bit and any eastern continuation**. Detection on the
resulting orbit is equivalent to exhaustion of the corresponding
successor FIFO. These two possible successor FIFOs agree in every
digit except the high just emitted. On j ≤ i, flipping that one
physical bit reverses the eventual verdict. This works with an
unbounded number of further writes still to run.

## Example and scope

For i=j=2 the ordinary runs are as follows. Command numbers start at
zero. A blank at command 67899 means 67899 commands were consumed.

| b | Commands reading D | Generated digit and its reread | First blank | First alarm |
|---|---|---|---|---|
| 0 | 64832, 67301, 67782 | 3 at 67883 | 67899 | 21762 |
| 1 | 64836, 67302, 67781 | 4 at 67884 | never | never |

The two initializations are ordinary orbits. The diagnostic edits
are separate runs. The native replay checks all 78 individual edits
on each example with `--exhaustive`. The all-time statements follow
from Lean.

This construction follows selected commands and compresses the
surrounding sweeps. The selector line has a prepared block per
right depth and therefore a known possible arrival date. The outcome
is computed along the way. A self-renewing line, a simulation of every
intervening command and a compiler for arbitrary Bobbin inputs remain open.

## Verification

Import `Rule30.MovingReelBeadResidual` and open `Rule30.MovingReel.Bead`.

| Modules | Results |
|---|---|
| [Bead](../../../Rule30/MovingReelBead.lean), [Route](../../../Rule30/MovingReelBeadRoute.lean) | X/Y initialization, toggle, escape and extinction |
| [Command](../../../Rule30/MovingReelBeadCommand.lean), [Verdict](../../../Rule30/MovingReelBeadVerdict.lean) | Ordinary command position, head and binary appendant, reread and full classification |
| [Field](../../../Rule30/MovingReelBeadField.lean), [Cut](../../../Rule30/MovingReelBeadCut.lean) | Independent western front and a cut inside the moving line with arbitrary eastern completion |
| [Signal](../../../Rule30/MovingReelBeadSignal.lean) | Physical input, command at each tap, write, terminal reread, exact verdict |
| [Causal](../../../Rule30/MovingReelBeadCausal.lean), [Residual](../../../Rule30/MovingReelBeadResidual.lean) | Counterfactual continuations, actual successor FIFO and all individual bit tests |

    lake build Rule30.MovingReelBeadResidual
    python -m research moving_reel_bead 2 2 0 --exhaustive
    python -m research moving_reel_bead 2 2 1 --exhaustive
    python -m unittest discover -s tests -p test_moving_reel_bead.py
