# An externally clocked counter that can change direction

A single evolving Rule 30 row supports any sequence of increments,
decrements and zero tests. It starts from a finite patch on blank
tails. The width grows by one bit per operation, so the input needs
no bound on the number of operations. No fresh data cells are loaded.
An **external observer** measures moving cells, times each operation,
and can flip one physical cell when the direction must change.

This is a register interface. An autonomous two-counter simulation
would still have to implement that observer and its control physically.

## Reading the live row

A visit lasts 256 ticks. As in the [three-bit drive](../probe_drive/README.md),
pin −1 is low for addition and high for subtraction. At physical tick
t, ray j is site t+j. The original three-bit register supplies the
low digit at each visit.

For k more bits put R = 8·2^k. Calibrate by recording the initial
row and comparing with the rows after 8, 16, 32, …, R visits.
The highest differing ray in each comparison is a tap. These
comparisons need only finite intervals since the westernmost one
moves two rays west per tick and all cells above −7 have returned.
The taps strictly descend. They remain valid until the pin changes.

An event of order k occurs when the three-bit digit and the first
k taps are all low. Exactly one such event occurs every R visits.
Let d be the wait from the current visit, counting zero for an
immediate event. The stored value is

* d in the subtracting direction
* (R−d) mod R in the adding direction.

Thus addition or subtraction at a fixed width needs a single visit
without edits. The value also has a direct binary reading. At each
lower precision, read the next tap on that precision's first event
after calibration. Compare it to the bit “adding and initially
nonzero.” Equality gives a high digit and inequality a low digit.
`Valid.digit` and `Valid.read` give this identity at every depth.

## Widen, reflect, then operate

A mixed request uses three parts.

1. **Widen.** Measure the next bit using the event above. Two full
   R-visit periods leave the current value at width k+1 unchanged.
   If the next bit was high, spend one additional R-visit period to
   clear it. The enlarged register now holds exactly the original
   natural number. A decrement request at zero ends here.
2. **Reflect if needed.** On a change of direction, calibrate at
   the enlarged width. Run to the old zero and remember the measured
   wait a. Flip only ray −1 at that event. Calibrate the new taps,
   run to the new zero, then wait a visits. The direction has changed
   and the number is restored, including the real three-bit register.
3. **Operate.** Take one ordinary visit in the requested direction.
   The new two low bits are already present after three ticks of
   that visit. Widening ensures that an increment cannot overflow.

Each calibration occupies a full period and leaves the value intact.
Both zero waits are measured on the evolving row. The observer
retains timing and tap locations. No counter value or arithmetic
answer has to be sent to the row. The mixed step costs at least
2R and fewer than 13R visits. That bound grows exponentially in
the number of operations with this widening policy.

## A checked trajectory

Start from the positive zero seed, let it run seven visits, then
request `+--+`. The initial precision is three bits.

| Starting visit | Value | Request | Visits spent | Physical change |
| ---: | ---: | ---: | ---: | --- |
| 7 | 7 | + | 17 | none |
| 24 | 8 | − | 161 | tick 32768, site 32767 |
| 185 | 7 | − | 65 | none |
| 250 | 6 | + | 429 | tick 131072, site 131071 |

The final value is 7 at visit 679. On the second reversal the new
zero takes 32 visits after calibration, so the wait cannot simply
be skipped. `--confirm` checks the observation history on a single
full Rule 30 cone including both interventions. The final
measurement pass takes place after the last requested operation.

```sh
lake build Rule30.DoubleTapeProbeMirrorBudget
make orbit_fast
python3 -B -m unittest discover -s tests -p test_double_tape_probe_mirror.py
python3 -B -m research double_tape_probe_mirror 7 +--+ --confirm
python3 -B -m research double_tape_probe_mirror 0 -- -+-++-
```

Lean names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror`.
`Valid.calibrate` and `Valid.clock` establish the chronological
experiment. `Valid.grow`, `Valid.reverse` and `Valid.pulse` give
the three physical operations. `mixed` handles every finite prefix
of any command stream. `physical` includes the time bound and
one-cell property for each operation.
