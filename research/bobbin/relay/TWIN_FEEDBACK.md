# A live AND feeding a repeated zero test

Two input cells now drive the [two-stage counter](TWIN_STAGE.md)
through a physical AND. The resulting count returns to the same zero
test indefinitely. The row has a blank east side and a common ultimately
periodic west side for fixed program settings. No controller inserts bits
between rounds.

## What happens on one orbit

At tick zero, sites 0 and −1 contain the complements of the operands
`p` and `q`. Site −2 is high. The only two operand sites are independent.
At tick one the cell at site −1 is consequently `p AND q`. Call this
cell `v`. An independent three-site setting `a` occupies rays 12, 24
and 25. Ray `i` means site `t − i` at tick `t`.

After thirteen more ordinary ticks a 48-ray header has exposed the
program. The first stage repeats `k` times, followed by a fixed transfer
and `j` second-stage records. At the cut after those records the exact
lengths of the two pulse trains, measured from tick 14, are

```text
forward = 132 k + 57 + (159 + a) j
rear    =  22 k + 10 + 30 j + (1 − v) k
```

The front extends into the future. The rear is described by inverse
scans and has an equivalent scheduled forward observation. Tick 14 is
the reference row for both traces. It takes additional time to see the
whole front or rear. With `a = 0`, `k = 2`, `j = 1`, the runner gives

| p | q | Tick 1 | Front | Rear | Returned counts | Later raw contacts |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 0 | 0 | 0 | 480 | 86 | 2, 0, 2 | 1, 0, 1 |
| 0 | 1 | 0 | 480 | 86 | 2, 0, 2 | 1, 0, 1 |
| 1 | 0 | 0 | 480 | 86 | 2, 0, 2 | 1, 0, 1 |
| 1 | 1 | 1 | 480 | 84 | 0, 2, 0 | 0, 1, 0 |

## Where feedback occurs

The common stock supplies a fixed allowance of `22 k + 10 + 30 j`
pulses. Removing that allowance by the scheduled inverse evolution
leaves `k` if the AND was low and zero otherwise. A single raw cell at
the next contact says whether this remaining count is nonzero. It
selects the following count through the same two stages, with a 46-ray
adapter in place of the original AND header. Every return has the same
counter encoding and the same remaining stock.

For `k > 0`, the first scheduled contact is NAND. The later contacts
alternate. At `k = 0` both count choices are zero. The program layout
sets `k` and `j` once. An arbitrarily large choice of `k` is possible,
but each fixed program visits only zero and `k` after initialization.

In a diagnostic copy, replacing only site −1 at tick 1 with an arbitrary
bit `v` selects the entire resulting count and every later contact.
The unedited theorem evaluates the original Rule 30 orbit. A separate
local theorem accepts *any* input count `i` in the standard short
encoding. It routes a generated `i ≠ 0` bit to the next count, and
proves that overriding just this bit chooses zero or `k`.

## Observation cost

Number the later zero contacts from `r = 1`. The formulas below use
exact integer arithmetic. The clock is fixed by the layout.

```text
span    = 46 + 2932 k + 1254 + 3493 j
cost    = 15 (22 k + 10 + 30 j) − 12
ray(r)  = 2 + span r
tick(r) = 1 + 2^(ray(r+1)+1) − cost r
site(r) = tick(r) − ray(r)
```

These are scheduled moving observations with exponential dates. An
intrinsic halt alarm and a controller that can drive general unbounded
updates remain open.

## Reproduce

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_feedback -k 2 -j 1 --rounds 3
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_twin_feedback.py
```

The [replay](bobbin_relay_rail_twin_feedback.py) truncates the common
stock just beyond the last sampled ray. Earlier samples are independent
of that truncation. The ordinary runner checks tick one and the entire
front marker, using AVX acceleration when available. Bit-parallel inverse
scans evaluate the rear and later contacts without advancing through
the exponential intervals. The tests compare the intervention logic
against a separate full-width scan implementation.

## Lean results

- [AndGate.contact](../../../Rule30/BobbinRelayRailTwinStageAnd.lean) and [AndGate.run](../../../Rule30/BobbinRelayRailTwinStageAndRun.lean) connect the two inputs to the tick-14 profile.
- [AndGate.ordinary_return and common](../../../Rule30/BobbinRelayRailTwinStageAndCycle.lean) prove repeated execution with common stock and eventual periodicity.
- [AndGate.signal, diagnostic and nand](../../../Rule30/BobbinRelayRailTwinStageAndPhysical.lean) give physical coordinates on the original and edited orbits.
- [Signal.tap and force](../../../Rule30/BobbinRelayRailTwinStageSignal.lean) and [Signal.ordinary and returned](../../../Rule30/BobbinRelayRailTwinStageSignalRun.lean) handle arbitrary input counts.
- [Signal.loop](../../../Rule30/BobbinRelayRailTwinStageSignalCycle.lean) and [Signal.causal](../../../Rule30/BobbinRelayRailTwinStageSignalPhysical.lean) give a repeated circuit and a one-cell intervention at any scheduled contact for the standard counter boot.
