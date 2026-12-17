# A generated parity decision on a fixed clock column

One cyclic tag program, with appendants **10** and **0**, implements
a parity test on every finite input label. The stationary Rule 30
detector reads sites 0 and 1 on every tick from initialization.
It sees **01** exactly on the labels with an even number of ones.
On odd parity the tape never empties and the detector stays quiet
forever. The same verdict comes from comparing column zero with
itself 13 ticks earlier.

A fresh generated head and its phase jointly decide the outcome.
The moving half-line starting at this actual head returns intact at
a later contact. The installer knows the selected command number
and reserves one late contact. This is a decidable family, with no
mechanism yet for an unknown command number.

## Which command matters

Write the label as z followed by w. Use a single zero for the empty
label. Let n be the length of w and r its number of ones. Write
P(v) for v with a zero before each bit. The initial source tape is

```text
00  P(w)  z 1 !z 0  P(complement(w))  (01)^(n+1)
```

Here ! means bit complement. The initial K = 6n + 8 commands
produce the following tape of length 2n + 4.

```text
0^r   z !z   0^(2n + 2 − r)
```

The first group of pairs writes r zeros. The middle four commands
write 100 or 010. Each remaining pair contributes a zero when
its second digit is high, completing the fixed length.

At **j = K + r** the head is z in phase r modulo two. The pair
contains one high. If it reaches phase zero, it appends 10.
Otherwise it appends 0. At command M = K + 2n + 4, phase zero
returns with exactly this appendant. The pair 10 repeats forever
and the lone zero drains on the next command. Thus odd parity
gives growth back to a persistent pair, even parity gives exhaustion.
Every accepted state has a Binary parse and the actual next move has
a unique duration.

## What the installer computes

The quantities below are used before ordinary Rule 30 evolution.
The installer does not run the source or calculate the activation
tick. It uses **r and z**, which together suffice to predict parity.
That dependence is an important limitation.

* The initial Binary age E is five plus twice the sum of
  `(1 + bit) · 2^i` over the initial source tape from left to right,
  with i starting at zero. The leading zero makes E equal three
  modulo four.
* Use F = 2^(2M + 8). The reserved tick is D = F − E. The receiver
  has F return links. Its contact site is 41F + 31 for the entire
  width. The earliest possible alarm is at D + 72 + 129F.
* The strobe length q is `1 + 2^j · (1 + 2z)`. Add `4 · 2^j` once if
  q is divisible by 13. The strobe stays fixed throughout a run.
* Use a unit-strobe reference with phase-zero Canal through −1,
  header 100 starting at zero, then blank. The width-only phase
  offset starts at zero. For i from 0 through M − 1, read tap i + 1
  at the current offset plus `3 · 2^i`. If it disagrees with i modulo
  two, add `2^(i+1)` to the offset. Each addition corrects this tap
  while preserving all earlier corrections.
* Load the moving strip at the offset plus qE, retaining every site
  on or east of tap j + 1. Use the standard [western preparation](../../../Rule30/CopperPlug.lean)
  to put the Canal transmitter immediately west of that ray at D.
  Translate the observer to zero. The exteriors have period 533
  on the left and period one on the right. The initial strip still
  distinguishes every label of a fixed positive length.

Let A be the Binary age at the generated command. Its low part
modulo `4 · 2^j` is `(3 + 2z) · 2^j`. Both **qA** and **qE + D**
have this same low part. At the genuine activation tick q(A − E)
and again at D, the calibrated tap is therefore z XOR the command
phase. All cells to its east also repeat. The activation precedes
D on every branch. On the draining branch even the last source
step precedes D. The monitor is always on.

## Examples and diagnostic copies

| Label | Command j | Moving tap | Generated read tick | Reserved tick | Alarm |
|---|---:|---:|---:|---:|---|
| 00 | 14 | −33 | 35,348,556,605 | 281,474,976,656,189 | yes |
| 01 | 15 | −35 | 74,486,198,061 | 281,474,976,657,197 | never |
| 10 | 14 | −33 | 243,679,832,989 | 281,474,976,656,285 | never |
| 11 | 15 | −35 | 217,020,968,845 | 281,474,976,657,293 | yes |

A diagnostic flip at the actual generated head excludes every parse
with that original head, at any address. It also reverses the later
contact bit. Earlier edits can disturb the transmitter, so this
alone gives no alarm guarantee.

A separate flip **at the reserved contact** exchanges the entire
rows for z and its complement, comparing each at its own D.
It changes a first alarm into permanent silence or silence into
a first alarm. Neither edit occurs in a clean run.

## Checks

* [Construction](../../../Rule30/QueueVetoParitySource.lean) and [source outcomes](../../../Rule30/QueueVetoParityLive.lean)
* [Phase choice](../../../Rule30/QueueVetoParityPhase.lean) and [reservation arithmetic](../../../Rule30/QueueVetoParityTiming.lean)
* [Panel](../../../Rule30/QueueVetoParityBoard.lean), [clock](../../../Rule30/QueueVetoParityClock.lean)
  and [repeat of the generated strip](../../../Rule30/QueueVetoParityRelay.lean)
* [Alarm](../../../Rule30/QueueVetoParityAlarm.lean) and [head intervention](../../../Rule30/QueueVetoParityControl.lean)
* [Finite patch](../../../Rule30/QueueVetoParityCode.lean), [input separation](../../../Rule30/QueueVetoParityInput.lean)
  and [simulation](../../../Rule30/QueueVetoParityResult.lean)

```sh
lake build Rule30.QueueVetoParityResult
python3 -m research queue_veto_parity
python3 -m unittest discover -s tests -p test_queue_veto_parity.py
```

The [independent check](queue_veto_parity.py) replays all labels
of lengths one through three, verifies each retained-strip period
and uses those periods to reduce the long dates. It replays a
shortened two-hop return on the true suffix. The complete flight
and infinite silent controls are proved in Lean.
