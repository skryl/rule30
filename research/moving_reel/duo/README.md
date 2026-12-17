# A later decision after a generated Bobbin continuation

The same pair of Rule 30 fields can give two distinct first report
times on inputs differing at one cell. If the first decision is
negative, a second arm follows as many more generated source reads
as desired. The second arm can either report or stay quiet forever.
The detector checks **0011 at sites −2 through 1** on every tick.

## Two successive rewrites

Use the [Bobbin depth substitution](../../forward_loom_bobbin/depth/README.md)
H(3) = 333033, H(0) = 0. After two loading sweeps the FIFO is

    H^(m+2+j)(3)   H^j(3)   DDDDD   H^j(3333)

Here m,j are nonnegative. The independent input bit b gives D = 1+b.
Use the [Bead record table](../bead/README.md) to encode these
digits as X/Y choices, finishing with XXXX and one zero.

For the first j sweeps, H loses a layer and each D writes its
opposite, 1 to 2 or 2 to 1. On sweep j the right guard reaches
its base and shifts the five writes to phase one.

* Five 1s emit five 3s. Those leave no highs. The remaining left
  operand drains by itself. This is the early branch.
* Five 2s emit five 2s. The next pass writes five 1s. There are
  now m more positive layers on the left. Each layer removed
  toggles all five digits. The last left 3 changes the write
  phase to one again. A final 1 writes a 3. A final 2 writes a 2,
  entering the fixed FIFO of five 2s at phase one.

Thus the early branch occurs for b = j modulo two. Otherwise m
even gives a later positive decision and m odd gives permanent
survival. [Source](../../../Rule30/MovingReelDuoSource.lean) locates actual
binary cyclic tag commands, their heads and the words appended
on both arms. No modified transition rule is used.

## One physical row

Use the [Dual](../../compass_growth/counter_race_dual/README.md) board with
inputs X = K(m), Y = j+1 and selector 1−b. Put

    K(n) = 2 + 12 floor((j+10)/12) + 6n
    L(k) = 22·2^k
    T(n) = 209 L(K(n)) + 55

Both arms are prepared on a finite interval with fixed exteriors.
The field sizes use m and j. No parity is evaluated in the encoder.
Changing b changes only the literal on the right.

At L(n), 0 ≤ n ≤ j, the upper moving line has the complement of
the source selector. The next tick writes its opposite one site
left. At L(j+1) this value reaches the first release cell. A low
there gives a first detector hit at 209 L(j+1)+26. This certifies
eventual exhaustion even if the left operand is still draining.

A high admits the second sequence of decisions. For n from 0
through m, use the single right-moving characteristic

    site(t) = 13 − T(m) + t

At T(n)−9 the bit on this trajectory encodes the earlier digit.
At T(n)−8 a local update complements it. Eight ticks later at
T(n) the characteristic carries that same new value. Adding one
to the bit gives the current source digit. Site 11 on the same row
is one exactly on the final visit. At this visit the characteristic
itself reaches site 13. Low gives the first report 26 ticks later.
High gives permanent silence.

[Pin](../../../Rule30/MovingReelDuoPin.lean) derives the samples from the
period-143 background. Six steps of the doubling clock alternate
T(n) modulo 143 between 0 and 110. This gives a literal toggle for
each reached n for both possible final parities.

## What the experiments change

Forcing only the first terminal high gives the later branch. All
subsequent characteristic reads agree with a legal high branch.
A second one-cell change at site 12 just before the last write
selects between silence and a later hit. The ordinary unedited
orbits need neither change.

Separately, flipping a characteristic bit just before **any**
renewal reverses all later sampled values, including the final
value at 13. This follows from propagation of the rightmost
difference. It does not prove the western guard survives such
an early edit. The detector guarantee for a late edit is at
the actual last write.

The lower arm is already in flight before the upper decision.
The source sweeps are represented by selected commands. The two
possible hit times depend on the input sizes. The construction
does not supply arbitrary new launch dates or a general moving
queue to detector link.

## Checks

Import [MovingReelDuoRenew](../../../Rule30/MovingReelDuoRenew.lean) and
open `Rule30.MovingReel.Duo`. The initialization and two recurrences
are in [Duo](../../../Rule30/MovingReelDuo.lean).
[Result](../../../Rule30/MovingReelDuoResult.lean) proves exact station
behavior and the two-switch diagnostic. Renew covers intermediate
characteristic reads and their changes.

| m | j | b | First source blank | First stationary report |
|---|---|---|---|---|
| 0 | 0 | 0 | 3016 | 9222 |
| 0 | 0 | 1 | 3066 | 18473 |
| 0 | 1 | 0 | 13921 | 18473 |
| 0 | 1 | 1 | 13871 | 18418 |
| 1 | 0 | 1 | never | never |

    lake build Rule30.MovingReelDuoRenew
    python -m research moving_reel_duo 0 0 0
    python -m research moving_reel_duo 0 0 1
    python -m research moving_reel_duo 1 0 1 --no-edits
    python -m unittest discover -s tests -p test_moving_reel_duo.py

The replay uses the exact sample cones. The final example checks
through tick 1177173. Permanent absence is the Lean result.
Physical work grows extremely quickly with K(m). Use
`--source-only` for larger parameters.
