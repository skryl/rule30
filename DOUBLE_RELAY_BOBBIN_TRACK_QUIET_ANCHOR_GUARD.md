# Six reversed receipts followed by a real high

At an [X opening](DOUBLE_RELAY_BOBBIN_TRACK_QUIET_ANCHOR.md) there are
**seven different physical copies of the same diagnostic**. Read them
from west to east in the moving frame. At an exhausted opening all seven
are high. Reversing the first six cells at their individual sample times
on a *single evolving row* leaves the seventh report and all repetitions
on that last ray high. None of the later bits is replaced. No source
command follows an exhausted opening.

For a live opening the ordinary seven bits are all low. Changing a
diagnostic on a live opening does affect a later command. With indices
starting at zero, reversing copy `i` preserves the first `7−i` command
bits and flips command `k+7−i` at its unmodified read date. The updated
pair of clock counters then differs. This diagnostic run need not be
a well-formed alternate input.

## Placement

The incoming byte has numerical value 0, 1 or 2. For each index
`i = 0,…,6`, use ray `tap(k+8−i)`. Read the reference pair at multiples
of `2^(k+1)` on that ray. Calibration chooses the first shift `p_i`
with three successive values `100`. Such a shift occurs before 384
because the sequence has even anti-period `2^(7−i)`. The full period
divides 256 reference steps. Later bytes cannot change this comparison.

With nominal elapsed time `E` at command `k` and slot `r`, the raw site is

```
t = E + 2^k (1021 + 1024i + 2p_i + 8192r)
x = t + tap(k+8−i)
```

The first resumed command uses `E + 2^k (8197 + 8192r)`. Subsequent
commands use the same formula with updated `E` and `k`. The dates are
strictly ordered, including when a later visit repeats an empty opening.
The construction uses the external timing and moving rays of Anchor.

## Verification

The Lean namespace is
`Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard`.
`high` covers every Weave table. `recovery` suppresses a single ray
and preserves the remaining eastern rays. `active`, `before`,
`first_change` and `halted` separate the live and exhausted command
effects. `survives` covers six successive interventions and all later
repetitions of the seventh signal. The proof uses one-sided propagation
of Rule 30, even when earlier interventions have modified cells west
of the next contact.

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorGuardBurst
python3 double_relay_bobbin_track_quiet_anchor_guard.py
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_guard.py'
```

The replay evolves every tick on a closed strip of 128 rays. A fresh
X0 and an empty write table give ordinary lows, eight commands and
exhaustion. The six reversals produce `0000001` with the last report
at `(3933691,3933663)` and its next repeat at `(6030843,6030815)`.
The first six rays need not all stay suppressed after multiple edits.
Separate Track launches test each single live reversal through its
first altered command.
