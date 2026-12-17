# One-site rerouting at every growth decision

The [nonperiodic two-counter program](../counter_scale/README.md)
has a second observer with a stronger intervention guarantee. At
**every completed X-zero selector on every input**, flipping a single
Rule 30 cell changes the chosen successor. The balances are identical
at the branch. The same observer then follows the alternate source
configuration for **all future instructions**, including every
subsequent growth round.

The ordinary execution uses one unedited finite patch with blank
tails. The flip is a causal diagnostic. The program starts with
`putX(X,Y)` and grows from m=X+Y+1 by copying Y into X and expanding
each pair of X into three Y. The last X-zero has (0,⌊3m/2⌋).
The incoming marker changes the active bit and subsequently toggles
the auxiliary. Its new value selects the next PC.

| Completed auxiliary | Successor | Next launch index |
|---|---|---|
| 1 | testY(0,⌊3m/2⌋) | ⌊3m/2⌋ |
| 0 | correct(0,⌊3m/2⌋) | ⌊3m/2⌋+1 |

On the ordinary orbit the measured correction sequence is not
eventually periodic. In both continuations every subsequent DECJZ
and INC has a distinct positive duration. The observer does arithmetic
on the current launch index, tracks the physical edge and obtains
new tap addresses from live scans. This remains a particular program
with an external observer. It supplies neither arbitrary control tables
nor a fixed-site detector.

## Why any single selector can be changed

In coordinates moving one site right per tick, the Rule 30 update
reads rays i, i+1 and i+2. A row with no data above zero returns
on the half-line i≥−d after 2ᵈ ticks. The proof extends the half-line
one ray at a time. If the new ray changes on the first period, the
same upper data make it change back on the second period.

At a completed selector the finite row has a leftmost 1 at s and
is blank above zero. The selector lies strictly between these two
bounds. The original row and the row with just that bit changed
therefore have the same edge. Each qualifies as a new source for
the [nearest-one scan](../../../Rule30/WatchHeadClock.lean). All its numerical
tap positions are measured again. This avoids having to change the
other cells to match a particular phase of the original pulse.

For the chosen next index n let

```text
W = −s
B = max(1,⌈5n/4⌉)
P = 2^(W+4B+2)
```

Read the nearest 1 strictly below s at ticks P and 2P relative to
this row. These give the active and auxiliary rays. Both observations
precede the next requested instruction. Use the same two launches
(6n−1)P and 6nP as in the [scale construction](../counter_scale/README.md),
with ages determined by the observed active distance. At the next
completed selector repeat the procedure on the actual row. This
procedure takes no future labels or predicted trajectory.

The price is extremely large waiting times. W includes all previous
edge motion. Each new period is exponential in this width. Even from
(0,0), the second calibration on the ordinary orbit waits 2¹²³³²
ticks for its first sample. The construction establishes existence
and exact causal dependence, with no practical runtime claim.

## Verification

```sh
lake build Rule30.CompassGrowthCounterFreshSwitch
python3 -m unittest discover -s tests -p test_compass_growth_counter_fresh.py
python3 -m research compass_growth_counter_fresh 0 0
python3 -m research compass_growth_counter_fresh 0 0 --flip
```

The replay checks one complete fresh round, retaining the full
finite row. It stops at the completed write and reports the power
of two for the next calibration. The two runs from (0,0) have the
same seed and five identical instructions. The first X-zero is at
tick 1025 and its second write at tick 1027. Changing ray −29
(physical site 998) changes correct(0,1) into testY(0,1). The full
post-write rows differ in exactly one site. Tests independently
reconstruct the initial patch and the post-write row by ordinary
light-cone stepping. Later rounds are covered symbolically by Lean.

All names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh`.

| Theorems | Claim |
|---|---|
| `twice`, `Ready.stable`, `Ready.train` | An arbitrary bounded upper word above its leftmost 1 produces a fresh train |
| `Ready.calibrated`, `Ready.timed`, `Legal.route` | Two real scans suffice and both occur in time |
| `Ready.values`, `Ready.received`, `Ready.observed` | Actual instructions and both physical writes |
| `prepare`, `loop`, `aperiodic` | Finite encoding, all unedited steps and nonperiodic measured choices |
| `Legal.contrast`, `Legal.persist`, `switch` | Single-site reversal at any round and both complete future trajectories |
