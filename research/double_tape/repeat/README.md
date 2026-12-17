# Automatic return of both command regions

[Rule30/DoubleTapeRepeat.lean](../../../Rule30/DoubleTapeRepeat.lean) proves
an unconditional recurrence on the same row as the
[controlled parity write](../switch/README.md).

Let H be the first stock site beyond the upper B marker. Let L be the
saved bit five sites below the lower command origin. In the frame
moving right at speed one, the full half-row from L upward returns
after

```
D = H − L
T = 2020 · 2^D ticks.
```

This is a proved period bound. It can be enormous. The proof does
not need a simulation for that many ticks.

* Above H the stock returns every 2020 ticks. If a half-row returns
  after t ticks, then the next cell below it returns after 2t ticks.
  Its Boolean difference from the starting value either vanishes or
  persists as the rightmost difference, in which case the second
  traversal complements it again.
* Applying this rule D times gives theorem `restored`.
  Theorem `recurring` proves that both original countdowns, their
  command states and the lower saved bit reappear at every multiple
  mT. Meanwhile the growing spatial register holds `a + m·2^D`.
* Every upper site at every offset u from mT reproduces the same
  measurement as at u, translated by mT physical sites. The original
  zero tests and B's conditional write on C therefore recur on one
  infinite trajectory.

The gaps between the certified sweeps may contain other activity.
The return reloads the same original command data each time. It
does not prove a state-dependent continuation carrying a newly
chosen counter value into the next sweep.
