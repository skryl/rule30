# Running parity can switch a stationary alarm

Four independent input streams sit on one Rule 30 row. Two streams
choose where to start. The other two toggle a bit and test that bit
as it travels back. Each successful test adds one pulse to an unbounded
register and delays **every subsequent test**. A fixed eight-tick word
at site zero can report whether the register has any excess pulses.

An ordinary run needs no interventions. Lean also checks a counterfactual
that changes one cell produced during execution. In a run with a single
successful test, that change alone can turn permanent silence into a
physical alarm.

## One example

In these commands the nearest slot is written first. The last selector
is the first shared high, so the machine executes slots 3, 2, 1, 0.
The streams are the two selectors, toggles and enables in that order.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.meter_live 0001 1111 1101 1100
python -m research.general.lamp_stop.meter_live 0001 1111 1101 1100 --threshold 3
python -m research.general.lamp_stop.meter_live 0001 1111 1101 1100 --threshold 3 --flip 1
python -m unittest tests.python.general.test_lamp_stop_meter_live
```

| Slot | Toggle | New bit | Enable | AND | Tick | Site with terminal receiver |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 0 | 355 | 2878 |
| 2 | 0 | 0 | 0 | 0 | 823 | 2640 |
| 1 | 1 | 1 | 1 | 1 | 1291 | 2402 |
| 0 | 1 | 0 | 1 | 0 | 1771 | 2176 |

The ordinary uncapped receiver reports a final zero with an eight-bit
word ending at tick 4632. With the terminal receiver, a nonzero excess
instead leaves site zero high forever from tick 5062. Flipping just
site 2402 at tick 1291 removes the excess. The last test now takes place
at tick 1759, twelve ticks earlier. Site zero emits `11010100` ending at
tick 5062. The same alarm occurs without intervention if the enables
are changed to `1011`. Raising the generated low at that same contact
then suppresses the alarm.

## What each record does

The [selector](METER_DISPATCH.md) occupies 152 sites. The additional
382-site toggle and 172-site conditional charge together occupy 554.
A record has 706 sites. In execution order, the physical instruction
sequence is

```text
selector → c := c XOR a → q := c AND b → pass c onward
                                         add q to the excess
```

Both toggle encodings cost 22 pulses. The charge costs 9 pulses plus
the generated bit q. The initial selected slot starts with four pulses
and c set to one. Each further selector costs eight pulses.

For first simultaneous high m, take any reached slot k and let d = m − k.
The live bit c is one exactly when the number of toggles from k through
m is even. If s earlier tests succeeded, the raw AND appears at

```text
tick t = 355 + 468 d + 12 s
site   = 139 + 706 k + t     (add 266 with the terminal receiver)
```

That formula describes a probe used in the proof and replay. No
component of the machine has to locate the moving probe. The row
already contains the circuitry that reads the generated value. The
next test is 468 ticks later if q is low or 480 ticks later if q is
high. The final pulse count is 35 + 39 m plus the number of successes.

## One fixed detector

For an uncapped board, the first of the two words in
[the eight-tick receiver](METER_BEACON.md) reports c. Inferring the
integer from the time of that word takes external arithmetic.

For the terminal receiver choose a public minimum selector index n.
All earlier slots must lack a simultaneous high. No selector at all
is allowed. Add a 266-site word that sets the final bit to one while
preserving the excess. It consumes exactly 15 pulses. On the west
prepare a finite patch depending only on n and the periodic clock.
The patch has an alternating exterior and observes the known earliest
date T = 1552 + 1170 n.

* If the first selection is n and **no test succeeds**, the ordinary
  clock changes its last high to a low and completes `11010100`.
* Otherwise the clock is still high at T. At that instant the entire
  western half-line is an alternating pattern through that high,
  locking site zero high forever. The clock never emitted the word
  beforehand. Every observation window ending at T or later has the
  wrong last bit.

Thus the same vertical word at the same physical site means acceptance
for every size. No timing arithmetic or signal search elsewhere is
needed. The receiver is programmed with a minimum, and it can reject
a result however late it arrives. This remains a **single deadline**
construction. It does not classify an arbitrary future halt after
an unknown number of instruction cycles.

## Lean entry points

All paths below point to kernel-checked statements.

* [Charge.pixel](../../../Rule30/LampStopMeterLivePixel.lean) identifies
  the generated AND and exact one-cell alternate trajectory.
* [Dispatch.charge](../../../Rule30/LampStopMeterLiveBoard.lean) supports
  arbitrary equal-width computations before and after every charge.
* [Parity.four and Parity.even](../../../Rule30/LampStopMeterLiveXor.lean)
  expose four input ports and prove the running parity. [Parity.active
  and Parity.first](../../../Rule30/LampStopMeterLiveParity.lean) prove
  the generated sites and ordinary first report.
* [Cap.zero](../../../Rule30/LampStopMeterLiveZero.lean) and
  [Cap.signal](../../../Rule30/LampStopMeterLiveCap.lean) test exact
  nominal delay on either register value. [Dispatch.test](../../../Rule30/LampStopMeterLiveTest.lean)
  covers even the absence of any release.
* [Parity.detect](../../../Rule30/LampStopMeterLiveAll.lean) gives the
  all-time equivalence for the parity program. [Parity.causal,
  Parity.remove and Parity.add](../../../Rule30/LampStopMeterLiveCausal.lean)
  cover the actual single-cell counterfactual anywhere in the program.
