# A period-13 receiver that can wait indefinitely

[Watch the break](https://rule30.computer/#circuits?demo=growth&mode=qport&t=3431) ·
[Compare the quiet row](https://rule30.computer/#circuits?demo=growth&mode=qport&word=2%2F0&t=3431) ·
[Pick a delay](https://rule30.computer/#circuits?demo=growth&mode=qport&word=1500&t=19525)

Watch **0010 at absolute sites −3 through 0** on every Rule 30 tick.
All first dates **25 + 13k** occur with finite inputs between the same
periodic backgrounds, for every k from zero on. On such a run the
ordinary 0011 loses its last bit at that date. This is the first
disagreement at site 0 with the value thirteen ticks earlier. An
input can also keep the oscillator running forever.

Three stronger properties hold.

* The exactly periodic medium stays quiet forever, even though every
  finite prefix of it allows a later break. Changing a **single bit**
  of that medium at site 533m + 19 gives the first break at 77 + 1677m.
* Both sides of this one-bit test also work with **finite eastern
  words and a blank tail**. For m = 2, site 1085 alone determines
  whether there is a break at tick 3431 or none ever.
* One break has an **infinite past** of missed trials. Each previous
  snapshot evolves thirteen ticks to the next, as an equality on the
  entire infinite row. The snapshots approach the undisturbed medium
  as one looks farther back.

These results concern the receiving end. They realize the delay
criteria of [Boundary](../../quick_stop/free_boundary/README.md) and
[Past](../../quick_stop/free_past/README.md) on this different period-13 wall.
The corresponding period-11 questions are separate.

## Watch a single column

Site 0 reads `0110101111001` on repeat while the receiver is quiet.
An alarm changes the final one to zero. For every armed row there
are three equivalent ways to detect the first break.

| Test at tick t | Readings |
| --- | --- |
| Across the row | `0010` at sites −3 through 0 |
| Down site 0 | `000` at ticks t−2, t−1 and t |
| Two readings of site 0 | Zero at both t−9 and t |

Start checking each test as soon as all its readings are available.
None uses the trial count or the clock phase. On the quiet cycle,
no three consecutive bits are low, and two lows never occur nine
ticks apart. When the first high goes missing, both conditions
fail on exactly that tick.

For this column, three consecutive samples and two samples nine
ticks apart are both sharp. At any smaller separation, the pair
seen on the first broken tick has already occurred on the same
run. This rules out **any** predicate of those two bits for first
detection on that tick, including tests that use only one of them.
It says nothing about later reporting, other columns or extra
state in the observer.

See [Vertical](../../../Rule30/CompassBellApertureSevenSoundPortVertical.lean)
for the quiet and positive proofs, the equivalence on arbitrary
armed inputs, and the lower bound. Run
`lake build Rule30.CompassBellApertureSevenSoundPortVertical`.

## Five inputs and an exact return

Install the [Canal medium](../../watch_head_canal/overview/README.md) through site zero.
The theorem covers **any eastern continuation** for which the pair
at 0, 1 stays free of 01 for ticks 0 through 13. These fourteen quiet
ticks suffice for synchronization.

At ticks 17, 30, 43 and so on, the first three eastern cells read
**110** as long as no earlier trial has triggered. Read a, b, c, d, e
at sites 4 through 8 in increasing order. The condition for the
clock to continue is

```
a AND (b OR c OR NOT (d OR e)).
```

Exactly 13 of the 32 operands allow that return. A return restores
the entrance thirteen ticks later, with the new operand supplied
by the evolving row. Otherwise the pair 01 arrives seven ticks
later and the four-cell word 0010 appears on the following tick.
There is no deadline for the number of trials. No trial times,
operands or phase information are used by the stationary detector.

In a diagnostic run, flip **site 4** on any trial that would return.
The very same site works for every trial on every quiet run.
It changes the return to a first error eight ticks later, regardless
of all other bits. This includes every trial on permanently quiet
inputs, even those where no remote change can get through to the
receiver. All ordinary runs are autonomous.

The Lean proof checks masks of possible six- or eight-cell prefixes
under the local rule. It considers both possible next eastern bits
at every tick. The synchronization proof discards paths that violate
the fourteen-tick premise. The remaining proofs of return and firing
do not discard any eastern continuations.

## Exact dates and a sensitive quiet limit

For a one-bit pair put m + 1 whole periods of the medium starting
at site 1. Append the six bits of 36, low bit first, then zeros.
The terminal prefix is a Canal lock. The second input changes
site 533m + 19. On that input there is a full 16-cell Canal packet
at site 533m on tick 76. Its appearance and the first report are
independent of **every site above 533m + 92**. This proves the
same result for a single change of the fully periodic row. Each
41-site transfer takes 129 ticks, which gives 77 + 1677m at site 0.

For any k let m be the integer quotient (k + 124) / 129. Restart
the positive row after 13(4 + 129m − k) ticks, and retain only
sites 1 through 25 + 13k from the snapshot. The periodic west is
in its original phase. The finite cone proves the eastern cut is
safe. This gives a first failure precisely at 25 + 13k. For
k ≥ 4 + 129j this finite input still agrees with the undisturbed
medium through site 533j.

## One history all the way back

The finite runs contain longer and longer chains of earlier
snapshots. A diagonal argument selects a limit on every finite
box of snapshot numbers and eastern sites. Locality promotes this
agreement to exact equality of successive whole rows under thirteen
Rule 30 updates.

Number the phase-zero limit snapshots backwards by k. Snapshot k
has its first loss after 25 + 13k ticks. It agrees with the periodic
medium through site 533j whenever k ≥ 4 + 129j. From snapshot
4 + 129j a genuine packet reaches site 533j after 76 ticks for
every j. Advancing all snapshots by 17 ticks gives a ready entrance
at every step backwards. The last operand triggers, and every
earlier operand returns. The diagonal choice is nonconstructive.
The finite input for each date above is explicit.

## Connection to a running tag system

Two senders now use the same receiver without preparing an
inspection time. Each input changes only literal data pins.

| Program | Condition | First break |
| --- | --- | --- |
| [Duo](../duo/README.md) | Empty tape | 207 on `0`, 714 on `1`, never on `01` or `11` |
| [Needle](../../watch_head_canal/needle/README.md) | A one in slot 1 | 311 on `01`, 493 on `11`, 1065 on `10`, never on `ε`, `0`, `1` or `00` |

In [Senders](../../../Rule30/CompassBellApertureSevenSoundPortSenders.lean)
Lean proves both single-column tests equivalent to each respective
source predicate. Reading the same one-symbol input `1` illustrates
the difference. Duo empties after consuming a generated zero.
Needle writes `01`, misses at slot 1 and repeats that process forever.
The largest marked command index in these two tables is three.

The same trial theorem applies to all the prepared
[Current](../current/README.md) installations.
With T the existing selected Queue contact tick, the first
72 + 10T trials return. Failure on the next trial is equivalent
to the actual generated mark at that contact. On the indefinitely
productive negative run every trial returns, and one diagnostic
flip at site 4 at any one of those trials would force the break.

The receiver has no maximum wait, program or scheduled stop. Current
still **prepares** the sender for a known candidate. The one-bit
and infinite-past examples use a traveling disturbance. A source
that autonomously delivers an unknown first mark of an unbounded
general tag computation remains open.

## Reproduction

```sh
node tests/site/site_port.mjs
python -m research compass_bell_aperture_seven_sound_port 1000
python -m research compass_bell_aperture_seven_sound_port 2 --remote
python -m research compass_bell_aperture_seven_sound_port 2 --remote --edit 117
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_port.py'
lake build Rule30.CompassBellApertureSevenSoundPortTag
```

The browser engine checks all 2,049 delays on the slider and all
16 one-cell pairs. The first Python run returns 1000 times and breaks at tick 13025. The
second shows the one-bit pair. The last replay flips site 4 on
trial 117 on each copy. The Python runs sample every tick through
their stated horizons or the first break. Lean proves indefinite
silence and all unbounded claims.

Open `Rule30.Watched.Control.Seven.Edge.Sound.Port`. See
`synchronize`, `renew`, `trip`, `characterize` and `live` for the receiver,
`report`, `sensitive`, `boundary`, `unlimited` and `advance` for finite
inputs, `complete`, `approaches`, `train` and `infinitePast` for the
limit and `current` for the tag example.
