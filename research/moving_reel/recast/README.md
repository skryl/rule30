# Returning an entire active Track word

The [Ballot receiver](../ballot/README.md) can carry **all bits of the
next true-half register** through the preceding halvings. On a live
pass the station receives every bit in order. Each one gives the
actual head value of a phase-five cyclic command and preserves the
complete unread suffix. A blank marks the end.

The input row contains copies of the literal candidates from one
supplied false-half register. The station selects the first enabled
candidate. Constructing and installing the next controller word on
the same orbit remains open.

## What the input contains

Let u have length n and let r be the [compiler's beacon site](../../coupler/beacon/README.md).
For each digit i of n, from the least significant upward, form one block.

* A zero digit contributes a blank.
* A one digit contributes the candidate at u[2^(i+1) · r], with zero
  outside the tape. It is followed by all literal bits of u at
  positions 0, 2^(i+1), 2 · 2^(i+1), …, followed by a blank.

Each block is built independently. The encoder copies every enabled
lane and never finds the winning digit. With D length digits, the
[space bound](../../../Rule30/MovingReelRecastSize.lean) is at most n + 3D
slots. Outside [−40−4576(n+3D), −40] the row is the common
period-143 background.

For every even-length halving the **entire row** after 143 ticks
equals the canonical row for the halved register. This representation
can omit cells that do not affect the active register. The first
true-half register is preserved in full.

## The selected pass

Let h be the first set digit, for analysis. At tick 143h + 132 site 5
identifies the candidate and site 3 holds its value.

* A low candidate gives the first `0011` at −2 through 1 exactly 31
  ticks later. The detector sees every tick starting at zero.
* A high candidate sets the marker at site 9. At T = 143(h+1) the
  [return invariant](../../../Rule30/MovingReelRecastReturn.lean) holds for
  the actual true-half register v. At T + 143i + 132, site 5 is high
  and site 3 is v[i] for each i below its length. Site 5 goes low in
  the following slot. No alarm occurs, ever.

The [read proof](../../../Rule30/MovingReelRecastRead.lean) identifies the
remaining spatial code at each slot. Two marked rows agreeing through
site 5 must encode the same word, even with different continuations.
For [each delivered bit](../../../Rule30/MovingReelRecastCommand.lean) the
ordinary command at offset 8i+1 of the active sweep has this value
and performs the corresponding append or skip.

[Recast.fixed](../../../Rule30/MovingReelRecastOrbit.lean) proves the same
existential equivalence as Ballot for the fixed two-counter compiler.
Every nonempty false-half register supplied from a nonhalting run
returns the whole active word. Its delivered bits agree with the
complements of the moving Queue samples at their respective commands.
The Queue samples and this receiver belong to separate Rule 30 rows.

## Causal checks

Two independent one-cell diagnostics are proved separately.

1. On a low winner, [flip site 9](../../../Rule30/MovingReelRecast.lean)
   at candidate contact. The alarm is suppressed forever. Eleven ticks
   later the station holds the same full active word and delivers
   all its commands.
2. On a high winner, bit i is at slot k = h+1+i. The
   [initial address](../../../Rule30/MovingReelRecastAddress.lean) is
   −129−143k, with a polarity determined by earlier slots.
   [Flipping it once](../../../Rule30/MovingReelRecastEdit.lean) reverses the
   reported bit and preserves the presence indicator and all previous
   contacts. The diagnostic makes no guarantee about subsequent words.

## Replay

```sh
lake build Rule30.MovingReelRecastEdit
python3 -m research moving_reel_recast 10000000100000001000 1 --full
python3 -m research moving_reel_recast 10000000000000001000 1 --full --diagnose
python3 -m unittest discover -s tests -p test_moving_reel_recast.py
```

In this small example r = 1. Both rows have eleven slots. The first
returns `111` at tick 429 and remains quiet. The second reports at
449. A separate diagnostic on the second row flips site 9 at 418
and recovers `101`. The Python checker runs the literal eight-rule
source independently of the receiver.
