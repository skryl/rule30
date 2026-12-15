# A moving transition distinguishes marked heads

Import `Rule30.ForwardLoomBlinkSimulation`. For any cyclic tag
program with a chosen phase, one fixed layout gives a local Rule 30
transition at every nonempty launch through a prescribed command
count. The direction identifies a marked one. An application to
SparseTag connects the first such transition to a stationary alarm.
Launch times and positions remain external data for the local test.

## Every legal command

Let H be the ordinary site of the moving data tap at a supplied
launch tick t. Look at H−2 at tick t and H−1 at tick t+1. These are
two samples on the same right-moving ray. The literal head is also
visible on H at t.

| Head | Phase | Two samples |
| --- | --- | --- |
| 0 | Either | 00 or 11 |
| 1 | Other | 01 |
| 1 | Chosen | 10 |

Write the launch row at H−2 through H as Y, A, B. The next sample
is Y xor (A or B). Calibration fixes B to the head and A to zero
on a low head. On a high head, Y is the phase match. This forces the
table. Neither a phase test nor a polarity correction is needed to
distinguish the falling transition.

The program and requested command count fix the layout before an
input is selected. The two calibration dates at command i are
5·2^(3i) and 7·2^(3i) in strobe units. Set B using the second date,
A using the first and Y using the second. The triangular Rule 30
update makes all three choices possible. A nonempty suffix leaves
all three sites unchanged at the corresponding legal launch.
The special case in which the suffix is empty is already included
in the calibration.

In `Rule30.ForwardLoom.Blink`, use `Window.entry` for any row
passing a complete parse, `actual` for the ordinary trajectory of a
finite word between fixed periodic tails, and `unbounded` for the
pointwise limit. The latter has no guaranteed periodic western end.

An alternate calibration can deliver any Boolean function f(i,B)
at one site. Set Y to f(i,0) on a zero head. On a high head the two
samples are complements, so exactly one equals f(i,1). Choose that
lag, zero or one, from the program and layout alone. The lag is
independent of the actual head and tape. See `single` and `cell`.

## A stationary alarm for SparseTag

The application is in `Rule30.SparseTag.Ratio.Blink`. It uses the
same 14-bit frames and nonregular promise as [Dial](FORWARD_LOOM_DIAL.md).
Put u = n+1 and N = 56u+28. There is one installation scheme per length.

* U^(3u) D U^u E produces a first mark after the full Ratio descent.
* U^m D U^m (DD)^(2u−m) E, with 0 ≤ m ≤ 2u, keeps writing forever
  with no mark.

Let I and a be the command index and age of the positive first
mark from [Ratio](FORWARD_LOOM_RATIO.md). The layout uses one signed
panel and a common odd rate M. The rate uses the 2u+1 balanced
reference dates only. The installer uses the raw input rank with
this rate. A reference with initial age zero recovers the original
input. See `original`, `observer`, `wait`, `initialized`, `correct`
and `inseparable`.

At every legal command i < I, `history` gives the literal head,
complete parse and transition on the actual orbit. All these tests
reject. On the positive input `signal` gives the first falling
transition at command I. The physical geometry is

| Quantity | Value |
| --- | --- |
| Contact tick T | 2^28·M·a |
| Head site H | 75362 + 49464·T |
| Receiver pin | H−1 at T+1 |
| Only possible report | 247002 + 164530·T |

The contact field has Y = 1 and A = 0. Those two values are fixed
by the installer on both branches. The initial bits below the
true head ray can depend on earlier upper trajectories. The true
head B at the contact comes from the unmodified Queue region.
Consequently its negation is delivered to the receiver by one
ordinary update. The [Balance](FORWARD_LOOM_BALANCE.md) receiver
has T+1 protective pairs and one low test. It reports only on
the falling transition, with the same detector on sites −64
through 0 at every ordinary tick. At this date on every negative
the head site is low and there is no complete nonempty parse
at any address. See `geometry`, `miss`, `signed` and `exact`.

## Causal tests

The ordinary positive orbit reports once. These are separate
experiments starting from it.

* Flip just H at T. Every high parse fails on that row and the
  report is suppressed forever.
* Flip just H−1 at T+1. The report is also suppressed forever.
* Apply both flips in order. The report returns.

The corresponding two single flips separately produce an alarm
on the ordinary negatives. Applying both restores silence.
Theorems `vetoes` and `reversed` prove the interventions.
More generally, `ForwardLoom.Blink.before` and `after` allow
unrestricted higher cells on the two respective rows.

The signed transitions are certified on supplied legal launches.
A transition elsewhere or at an unrelated tick need not be a
mark. The installer selects one terminal date and supplies the
guarding pair of bits there. The proof gives no autonomous search
over future command sites and no causal dependence on every earlier
transition. Universality remains open.

The tests for `forward_loom_blink.py` include a generated high at
ordinary tick 98, an explicit fixed-site cone and both pulse
directions. The full sparse receiver is too large for direct replay.
Its unbounded timing and rejection results use the Lean proofs.
