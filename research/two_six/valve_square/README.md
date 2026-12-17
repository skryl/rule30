# A legal continuation after a physical branch intervention

The [dual-predicate observer](../valve_dual/README.md) can now resume
an unbounded, valid two-counter computation after a [single-cell
intervention](../valve_dual_pulse/README.md). The selected bit travels
through a Rule 30 tick, changes the conditional decision, and survives
all subsequent recovery writes. A second intervention is available
after any positive number of further source instructions.

## Two arithmetic sweeps per source instruction

Store `5 × 4^X × 9^Y` in the existing dual alphabet. At each source
checkpoint the low symbol is exactly `(X=0, false, Y>0)`, in order
of increasing tap index. In particular, its middle bit never varies.

| X | Y | Low base-six digit | Stored symbol |
| --- | --- | ---: | ---: |
| Zero | Zero | 5 | 1 |
| Positive | Zero | 2 | 0 |
| Zero | Positive | 3 | 5 |
| Positive | Positive | 0 | 4 |

The multiplier 5 leaves divisibility by 2 and 3 unchanged. To double
both exponents, give every program label a second copy. The first
copy performs the arithmetic and sends either exit to the second.
The second repeats the operation using the original destinations.
A positive even register stays positive after the first decrement,
so both tests agree. HALT remains fixed. The standard row-only
observer accepts this compiler's output without any change.

## Trigger and recovery

At the final request of each pair of sweeps, a first-hit warning
arrives one tick before the next decision. Toggle the selected cell
on a second trajectory, then use ordinary Rule 30. The final alignment
time and earlier alarm are unchanged. Rediscovery on the changed row
gives the same physical addresses through the selected tap, inclusive.

Reset the event clock on that tap. The first request protects the
already present modified bit together with the entire earlier prefix.
For X it requests just the two upper digit bits and a new sentinel.
For Y it requests just the sentinel. Subsequent writes append the
remaining digits and the ordinary observer resumes.

Two alternatives for the requested suffix are verified.

* With a supplied suffix one can keep the full untested register
  and set the tested register to any count of opposite zero status.
* A bounded response reads only two predicates. The untouched
  predicate comes from a three-site neighborhood at the warning.
  The selected predicate comes from the actual changed cell one
  tick later. Each register becomes 0 or 1 according to its new
  zero status. The response uses only the following four words,
  including their leading symbol.

| New X | New Y | Coded word |
| ---: | ---: | --- |
| 0 | 0 | 1 |
| 0 | 1 | 5 3 3 |
| 1 | 0 | 0 5 4 |
| 1 | 1 | 4 4 1 4 4 |

The reset is an externally triggered experiment. Trigger detection,
clock state, probe control, a deliberate intervention and suffix
selection remain external. Waiting for a new alignment can be long.
The normal unedited program requires none of the reset actions.

## Checks

All theorem names below belong to `Rule30.Two.Six.Valve.Square`.

| Theorem | Result |
| --- | --- |
| `physical`, `equivalent` | Three literal predicates and ordinary halting equivalence |
| `available`, `Switch.control` | A one-tick warning and opposite conditional mode |
| `Restored.receive`, `Restored.correct` | The modified bit controls the resumed branch and subsequent alarms have the revised semantics |
| `finite`, `decoded`, `launches` | The two-bit response works and changes the receiving mode |
| `correct_response`, `reusable` | Correct future alarms and further branch interventions |

```sh
lake build Rule30.TwoSixValveSquareResponse
python -m unittest discover -s tests -p test_two_six_valve_square.py
python -m research two_six_valve_square
python -m research two_six_valve_square --port-test
python -m research two_six_valve_square --port-test --axis Y
```

The first replay boots the real doubled DECX program at tick
5,819,086. The two port tests use a shorter physical fixture with
a low digit and two zero pads to check both branches through
rediscovery and recovery. They do not run a complete doubled
instruction. The fixture results are

| Edited register | Warning | Arrival | Recovery ticks | Protected taps | Mode change |
| --- | ---: | ---: | ---: | ---: | --- |
| X | 9,884,084 | 9,884,085 | 10,110,976 | 11 | stay to half |
| Y | 10,954,700 | 10,954,701 | 13,746,176 | 13 | stay to third |
