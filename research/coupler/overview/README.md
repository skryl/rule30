# An active-low Canal sender

A single zero at the edge of a prepared strip sends a packet through any
number of [Canal stations](../../watch_head_canal/repetition/README.md). A one keeps
the whole line silent forever. Sites farther east can have arbitrary values
in both initial rows.

Place the sender at site `b = 41n` so the receiver is always at zero.
Fill the half-line through `b` with the period-533 Canal background at
phase 4. Sites `b+1` through `b+30` contain `0x1810d0c7`, least significant
bit first. Site `b+31` is the contact. Run ordinary Rule 30.

| Contact | Sender | First 01 at sites 0, 1 | First missed high at site 0 |
| --- | --- | --- | --- |
| 0 | Produces the 16-bit packet `0xadb` at tick 72 | `72 + 129n` | `73 + 129n` |
| 1 | Reaches a permanent quiet state by tick 42 | Never | Never |

The receiver compares the current bit at site zero with its value 13 ticks
earlier. It can report on any disagreement. It needs no launch time,
distance or expected arrival tick. On a zero input the first disagreement
is always a high becoming a low.

## What this contributes

This complements the active-high [Funnel](../../forward_loom/funnel/README.md).
A cleared bit can start transmission without an inverter or a guard to
its east. The input is read once from the prepared row. The unbounded
delay above comes from distance chosen at initialization. It gives no
way to wait an unknown time for a Queue write. Coupling such a write
would require a reachable sender state, intact stations through the
waiting interval and exclusion of false signals on all ordinary writes.
The quiet branch here locks permanently.

## Proof and replay

[CouplerPlate](../../../Rule30/CouplerPlate.lean) checks both possible values of the
next unknown eastern bit at every transition. [CouplerBit](../../../Rule30/CouplerBit.lean)
proves arrival and silence on complete rows. [CouplerClock](../../../Rule30/CouplerClock.lean)
proves the first missed high and the exact single-cell criterion for every
distance. The main statements are `Rule30.Coupler.Panel.correct` for arbitrary
suffixes and `Rule30.Coupler.origin` for the zero-tail installation.

```sh
lake build Rule30.CouplerClock
python3 -m research coupler
python3 -m unittest discover -s tests -p test_coupler.py
```

The Python checks reproduce both tables and replay finite examples on
four periodic tails. The claims for arbitrary times, distances and
suffixes use the Lean proofs.
