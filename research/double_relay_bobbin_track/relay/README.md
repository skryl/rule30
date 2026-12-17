# One live head controls two physical outputs

At the appointed command, change **only the decoded head cell** on a
diagnostic copy. Both outputs invert. One is the first five zeros at
site 73 on the west. The other is a repeating four-cell pattern on
the east-going input ray.

The installer needs the [Quiet](../quiet/README.md)
reader and its chosen date. The strong causal statement concerns the
single cell on the actual command row. It does not imply that the
initial preparation hides its value. In particular a generated command
at index k beyond the input can be predicted from the date t alone
given k, by taking the parity of `ceil((t+3)/2^(k+1))`.

## One common contact row

Choose command k at time t, with any number of missed opportunities.
Set `J = Solo.Gate.port (t+1) n` and translate the incoming ray so that
the head b reaches J at t. The whole row at time t has the form

```
... fixed western guard 1 | b | 00...00 11 000...
```

On the right, the adjacent pair starts at distance
`D = −1 − tap(k+1)`. On the left the target is independent of b.
Immediately west of b the fixed high saturates the OR in Rule 30.
After one tick every cell below J agrees with the Solo gate register.
The cells at J and J+1 are respectively `!b` and `b`. The former chooses
the [Welcome](../../watch_head_canal/welcome/README.md) receiver. A high head
produces its first 00000 at site 73 starting at
`Welcome.arrival(t+1,n)+43`. A low leaves the background intact forever.

[QuietRelay](../../../Rule30/DoubleRelayBobbinTrackQuietRelay.lean) solves for a
finite initial patch with the same 137-periodic western tail and blank
eastern tail as [Beam](../beam/README.md). The inverse
takes two moving inputs only at ticks strictly below t.
[QuietRelayFlip](../../../Rule30/DoubleRelayBobbinTrackQuietRelayFlip.lean)
proves the single-cell intervention also has a complete receiver history.
[QuietRelayRun](../../../Rule30/DoubleRelayBobbinTrackQuietRelayRun.lean)
proves the exact whole-row form and preservation of every earlier tap.

## Four raw cells after the collision

For k ≥ 3, let s be the delay to the pulse. For D ≥ 22,

```
s = 4 floor(D / 8) + [3,5,7,2,7,11,8,4][D mod 8].
```

[QuietClash](../../../Rule30/DoubleRelayBobbinTrackQuietClash.lean) gives the
remaining delays for 6 through 21. It computes the first 22 cells of
the left-going pair front. From tick 24 on, these cells have period four.
At time `t+s`, read sites `J+s,…,J+s+3` in increasing order.

| Head | Four cells |
|---|---|
| 1 | 0001 or 0010 |
| 0 | 1001 or 1010 |

Only the distance determines which of the two suffixes occurs. The same
four cells in moving coordinates recur every `2^(k+2)` ticks. This
requires no modifications after initialization. It even holds on the
bare Quiet orbit. [QuietSteer](../../../Rule30/DoubleRelayBobbinTrackQuietSteer.lean)
shows the two high words are exactly usable [Steer](../../quick_library/steer/README.md)
west entrances **if** separately supplied with the right western medium
at that instant. The ordinary eastern output itself travels at speed +1.
[QuietRelayReport](../../../Rule30/DoubleRelayBobbinTrackQuietRelayReport.lean)
proves both observations and all diagnostic repetitions jointly.

## Replay

Run `make orbit_fast` and `python -m research double_relay_bobbin_track_relay`.
The replay scans the stationary detector every tick through the
site-zero delivery date, alongside the earlier and moving probes.

* Starting from 1 with rules 000001 and ε, the first command writes
  the 1 read six commands later at `(379,18837)`. The first five zeros
  finish at tick 64523. The moving strip reads 0001 at ticks 390, 646
  and 902. Flipping only the head at contact suppresses the alarm and
  changes all three words to 1001.
* Tapes 0000001 and 0000000 with an empty appendant have a shared
  appointment at `(253,12947)`. Their whole rows differ in just this one
  cell at that time. Flipping the low reproduces the high branch with the
  first five zeros finishing at tick 44247. This matched test uses an
  original input digit. The preceding example tests an appended digit.
