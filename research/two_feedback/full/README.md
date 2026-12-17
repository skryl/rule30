# A stationary two-counter simulation with live zero feedback

`Rule30.Two.Feedback.Full.correct` proves halting equivalence for
**every natural pair X,Y** in a single six-instruction program. The
same fixed spatial detector handles all inputs, independent of time,
placement, and patch size. Its word occupies sites −64 through 72.

```
testX    DECJZ X testY checkY
testY    DECJZ Y testX refill
refill   INC Y testX
checkY   DECJZ Y sink stop
sink     DECJZ Y sink sink
stop     HALT
```

The nonzero exit decrements. Each pass consumes one X and changes Y
by `y → y−1` for positive y, `0 → 1` otherwise. When X reaches zero,
a final Y test halts on zero and enters the nonhalting sink otherwise.
Thus the program recognizes `Y ≤ X` with `X−Y` even. The encoder
zips unary tracks without computing the outcome.

## Physical return

The input has two unary amounts X and h, plus a wide packet holding
one live bit b. `Y = h+b`. Canonical inputs set h to Y and b to zero.
The two possible initial low bits use identical left halves and patch
placement. Independent unary counts and a live low bit let a positive
Y decrease through zero and repeatedly revisit both choices.

At each return use coordinates relative to its launch. X zero is
`!r[-1] || (r[-13] && r[-763])`. The distant bit recognizes the final
inverter followed by a clock. Left permutivity transports the first
bit where the next commands differ to that exact launch address.
At tick 1, sites −18 and 74 give h-positive and b. At tick 98 of an
active pass, site 25 is **the full Y-zero decision** and site 33 the
residual low bit. Their XOR arrives as the next low bit, 520 ticks
from launch and 240 sites left, in exactly the same packet format.

For canonical input and `Y ≤ X`, complementing only the computed flag
on **any one** of the X active passes reverses whether the stationary
word ever appears. This includes early passes where Y is still large.
For `Y > X`, either execution retains a positive high part at X
exhaustion, so both reject. `Full.changed` specifies the raw site,
tick, and outcome for arbitrary b. `Full.sensitive` restates the
comparison in terms of source halting. The ordinary run has no edits.

## Detector and initialization

The zipped letters are `01` when both tracks remain, `10` for X alone
and `00` for h alone. The tape ends with one more `10` and d uniform
clock turns pulled back from the alternating wall. The final inverter
and `d mod 8 = 4` together preserve the low bit. Any surplus high
symbols force rejection. Let `n = max(X,h)+1` and `k = 40 n + d`.

* `Pad.chooseDelay` tries `d = 12+48 n`. It checks the negative
  64-site section of the detector at every early tick for each suffix
  of the mixed tape. The entire checked cone lies left of all data,
  including the possible diagnostic edit.
* If this finite check fails, `d = 12+81640 n` gives an unconditional
  bound. The early detector cone then agrees with the recurring clock
  background by the left synchronization and prefix bounds. This
  conservative fallback may be expensive to materialize.
* The finite patch has length `72 k + 102` and begins at `−66 k`.
  The left period is `10` indexed outwards and the right side blank.
  Pass i launches at tick `520 i`, centered at `6 k − 240 i`.
* The packed detector word is `0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa`
  with its low bit at −64. The clock and wall arguments from
  [the one-bit version](../parity/README.md) rule out every hit
  except at `13 k + 4`. `Full.pulse` characterizes that tick exactly.

```
python -m research two_feedback_search
python -m research two_feedback_full 4 2
python -m research two_feedback_full 4 2 --edit 0
python -m unittest discover -s tests -p 'test_two_feedback*.py'
lake build Rule30.TwoFeedbackFullSimulation
```

The search script recovers the joint flag, input and residual taps and
regenerates the packed certificates in `TwoFeedbackGate.lean`.
The replay uses one Rule 30 cone with no supplied source trajectory,
checking the literal pattern at every tick through the permanent
pinning bound. With `(4,2)` the ordinary hit is at 5880. A single
change to the first decision suppresses it.

The `Two.Realizes` invariant has a positive duration of at most 519
ticks per instruction, plus a terminal reporting delay. Once the
nonhalting sink is entered its relation requires continuing silence.
The theorem concerns this fixed decidable program. The two high
tracks are consumed monotonically and only the one low bit is
rewritten. General counter increments and arbitrary program dispatch
remain open.
