# A moving scan with three possible writes

A single Rule 30 orbit launches a scan every 32 ticks. On the reference
input the scans reach arbitrarily deep into storage. The first departure
from a periodic word and its two neighbors direct a write two, three or
four addresses farther into storage. The selected bit flips and is then
restored. Its intermediate value can control a different write hundreds
of ticks later.

Two results apply at arbitrary depths.

* A first write can enable or suppress a later write on an independent
  bit. Both operands can be chosen by changing at most two initial cells.
* At the first departure a nonlinear gate can write the NAND of two
  inputs. That value drives an XOR on a third independent input one
  tick later and recurs indefinitely.

Both are ordinary, unforced evolutions. Separate one-cell interventions
test which signals matter. The observations follow moving sites. The
construction provides no stationary halt detector or universal instruction
interpreter.

## A literal example

Start with the period `11100` on sites below zero, aligned with a one
at every multiple of five, and zero on the right. Optionally complement
sites −18 and −20 independently. Call those choices `b` and `c`.

| Tick | Physical site | Bit | Operation |
|---:|---:|---|---|
| 448 | 430 | ¬b | Read old value |
| 453 | 435 | b | Write W |
| 458 | 440 | ¬b | Restore |
| 1024 | 1004 | ¬c | Read V |
| 1026 | 1008 | b | Recover W literally |
| 1029 | 1009 | V XOR W | Complete the update |

All four cases share the same first write address. The later first
departure depends on the earlier result. In address order increasing
to the left, the result is as follows.

| W | V | Updated V | Later first departure | Later selected write |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 6 | 9 |
| 0 | 1 | 1 | 9 | 11 |
| 1 | 0 | 1 | 4 | 6 |
| 1 | 1 | 0 | 4 | 6 |

When W is zero, address 6 holds at this operation and a deeper write
takes place. For W equal to one, address 6 is that scan's selected
write. Changing only site 435 immediately after tick 453 preserves V,
complements the recovered W and complements the result in all four
cases. This diagnostic does not enter the autonomous execution.

[Example.bridge and Example.literal](../../../Rule30/CompassProbeExample.lean)
verify the addresses, raw observations and intervention.

## Storage and timing

Write `x_t(j)` for the physical cell at site `t+j` after `t` ticks.
It evolves by

```text
x_{t+1}(j) = x_t(j) XOR (x_t(j+1) OR x_t(j+2)).
```

The reference row is `rail(j) = [j mod 5 < 3]` below zero, and zero
elsewhere. At times `32n` the entire half-row `j ≥ −13` returns. The
addresses are `j = −14−d`, numbered from zero outwards. The reference
bits at these addresses read `11001` repeatedly. An input word gives
the XOR differences from this reference, zero beyond the finite input.
The left and right periods are fixed.

[The tape invariant](../../../Rule30/CompassProbeTape.lean) describes the whole
row at every launch. Each updated bit is the previous bit XOR a function
of nearer addresses. The first `w` bits thus return after `2^w` launches,
and an inverse recovers any earlier prefix from one of the same width.
Beyond `length + 64n` the reference phase has shifted by `n` positions.
An arbitrary finite launch prefix can be loaded in advance. In
particular [prepare](../../../Rule30/CompassProbeLoad.lean) sets a launch number,
depth, write selection, old target and arbitrary following data.

At launch `n` inspect successive 20-cell blocks of the following
left-moving window. For address `d` the observation is

```text
wait(d) = 10 floor(d / 20)
tick    = 32n + wait(d)
site    = 32n − 14 − wait(d) − (d mod 20).
```

Read each block from right to left. [Contact.sound, detects and
resumes](../../../Rule30/CompassProbeContact.lean) show that the first discrepancy
in this moving scan is **exactly** the first discrepancy at launch. A
scan stays silent forever precisely when the entire launch row is the
reference. This can happen at most once on any valid input. Silence
alone gives no finite positive detection of the empty row.

[The clock](../../../Rule30/CompassProbeClock.lean) gives the depth on the
reference run. For every positive `n` its first departure is at
`tap(ν₂(n))`, where `ν₂(n)` is the number of trailing zeros in the
binary launch index. The taps grow strictly, beginning at
`0, 1, 3, 5, 7, 9, 12, 16, 22`. The infinite growth follows from
the clock proof independently of this finite list.

## The physical gate

At the first departure `d`, call the raw bits at addresses `d` through
`d+5` A through F, in order. Set `M = [(−14−d) mod 5 ∈ {1,4}]`.
Use the same moving addresses five ticks after contact.

| Condition | Selected offset | Selected bit |
|---|---:|---|
| A ≠ B | 2 | C |
| A = B and C = M | 3 | D |
| A = B and C ≠ M | 4 | E |

The bits from A up to, but excluding, the selection are unchanged and
the selected bit toggles. Ten ticks after contact the selected bit has
its old value again. There is no assertion that all farther bits hold.
[Gate](../../../Rule30/CompassProbeGate.lean) verifies the local rule for all
five phases, sixteen neighboring data choices and thirty-two possible
right continuations in the longer light cone. [Pass](../../../Rule30/CompassProbePass.lean)
transports it to arbitrary scan distances with unrestricted deeper data.

The five-tick value of D has an additional useful formula, even when
another bit is selected.

```text
D' = D XOR ¬M XOR ((A = B) AND C).
```

Set B so `[A = B] = a`, C to `b` and D to M. At the write, D now
holds `W = NAND(a,b)`. Arrange E and F to hold 0 and `f` at that
same tick. Rule 30 sends F to `f XOR W` one tick later. The mixed
prescription of launch and write values is triangular, so a finite
input always exists. [Nand.prepare and Nand.Inputs.use](../../../Rule30/CompassProbeNand.lean)
prove this for every depth and all eight settings of the inputs.
The same W and f participate every `32 · 2^(d+6)` ticks. In the
separate diagnostic, complementing the first completed W reverses
the result at **every** such use, leaving f unchanged at the read
dates. [The return proof](../../../Rule30/CompassProbeReturn.lean) applies
to the edited orbit as well.

## Delayed use at unbounded addresses

Fix a first scan on the reference orbit, with selected address `s`.
Choose a later launch `m` after the first write whose first departure
is beyond `s+4`. Consider the initial row with only the bit at `s`
complemented. Its later scan meets a departure at `s` and selects
an address `u` between `s+2` and `s+4`.

Now vary both initial bits at `s` and `u`. Let W be the first
written bit, R its value on the reference run and V the bit at
address `u` at time `32m + wait(s)`. W and V are independent.
The later scan first meets a departure at `s` exactly when W differs
from R. Five ticks after the read of V, address `u` contains

```text
V XOR W XOR R.
```

[Transfer.program](../../../Rule30/CompassProbeTransfer.lean) proves the
four possibilities. [Transfer.forever](../../../Rule30/CompassProbeFeedback.lean)
shows that the same input works at every launch
`m + 2^(u+1) k`. In a separate experiment, complementing only W at
the moment it is written on the reference run moves the later first
departure to `s` and enables a nearer toggle. Its location can differ
from `u` because the deeper data at that time can depend on the
earlier history.

[continues and chain](../../../Rule30/CompassProbeChain.lean) provide arbitrarily
long delays for every positive first launch and an infinite sequence
of linked observations on the reference orbit. Take successive launch
numbers `2^(9k)`. Each selected address is at least seven positions
farther out than the previous one. The reference result at each step
suppresses a closer toggle on the next scan. Changing that result
would activate the closer toggle.

This chain proves sensitivity to prior physical writes at unbounded
depths. Independent programming of each *pair* does not imply a
simultaneous compiler for arbitrary infinite chains. Changing even a
single initial bit can bound the later reachable depths. Also, in
the right-moving coordinates, a farther address cannot change a nearer
one. A reusable computation must preserve a usable representation of
the remaining data as its active region changes.

## Verification

```sh
lake build Rule30.CompassProbeNand
python3 -m unittest tests.python.compass.test_compass_probe
python3 -m research compass_probe --first 14 --second 32 --repeats 2
```

The [independent replay](compass_probe.py) uses packed predictions and
ordinary Rule 30 windows from the native runner when available.
[The tests](../../../tests/python/compass/test_compass_probe.py) include all 2,560 gate cones,
256 consecutive scans of the reference orbit, loaded prefixes,
four delayed transfers, isolated interventions and a NAND at depth
4,096. The tests are finite. The arbitrary-depth and recurrence
statements come from Lean.
