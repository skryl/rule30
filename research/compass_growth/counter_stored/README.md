# A stored two-counter program and one external countdown

One fixed binary encoder and one fixed observation algorithm work
for **every finite two-counter instruction table**. Each program
starts from a finite Rule 30 patch between blank tails. At a due
tick the observer sees only a padded finite crop of the current
physical row. It obtains the complete program, PC, both balances
and the gate output afresh. No program or exact support width is
supplied to the observer.

The only persistent external state is a countdown initialized to
one. At positive values it decreases by one, without reading the
row. At zero the observer reports the current instruction, emits
a gated alarm for a physical HALT write and reloads the countdown
from that crop. On every ordinary tick the alarm fires **iff** the
tick is the post-write date of a halted source configuration.

**Scope.** This is an adaptive observation result. A reload uses
unbounded transient computation, including full-crop access, table
decoding, arithmetic and choosing a later sampling time. Even the
width at ordinary instruction dates encodes the state. A gated
alarm has no false positives between visits because the clock
disables it then. This gives no fixed spatial detector or autonomous
machine control and does not prove Rule 30 universality.

## Size of the ordinary countdown

Let V denote the current occupied span. At every ordinary observation
the reloaded value R is strictly below 256V, uniformly in the table
size and register values. The level needed by the next state rises by
at most two. On the ordinary marker orbit this makes the next radix
at most four times the current one. Applying the fourth-power width
bounds gives the countdown estimate.

The external timer can therefore use **one cursor and 512 finite
residues**. Place the cursor at −⌊R/512⌋ and retain R mod 512. Its
position lies between the actual physical endpoints at every tick.
During a countdown the cursor stays still or moves right by one.
At position zero with residue zero it reads the crop and reloads.
That reload can move the cursor nonlocally. After a gate edit the
countdown still works, but the ordinary span bound no longer applies.

## How the table is stored

Let k be the maximum source label. Use the self-delimiting
[ROM](../../../Rule30/TwoRayROM.lean) with k zeros then one, followed by
one record for each label. Each record has three flags for halt,
decrement and X, then two k-bit one-hot destinations. All zeros
denote label k. Append a k-bit one-hot PC. The combined record
has N=(k+1)(4+2k)+k bits and is packed little-endian as Q.

The [geometric observer](../counter_table/README.md) uses
the lifted label Q, with maximum label K=2ᴺ−1. Its size parameter
is L=max(2M+4,N), where M=X+Y. The encoded source input consists
of Q, X and Y in little-endian binary. In each of the first two
fields prepend one to every bit and append a zero separator.
Both possible outcomes of each gate change only the PC portion
of the label. No future execution trace is part of the input.

In the physical crop find the rightmost and leftmost ones. Their
difference V is the occupied span. The rightmost one identifies
ray zero. The geometric header was written one tick earlier, so
use W=V−2 and recover the control digit before knowing k.

```text
B = 2^floor(log₂(W)/4)
Q = floor(W/(2B³)) mod B
```

The first set bit of Q tells the decoder k. The ROM and PC now
determine the instruction. For DECJZ the physical contact writes
the zero bit. For INC the observer adds the unit written at the
marker edge. HALT stutters and the write enables its alarm. One
step of triangular inversion recovers the previous unary marker
while ignoring the new gate bit. The measured bit independently
selects the updated label and amounts.

## What one edit changes

At arbitrary instruction n let t be its completed write tick.
The site is its decoded moving port plus t. Replace just that
physical bit, continue ordinary Rule 30 and leave the observer
running. The timer is already zero at t. It consumes the altered
bit and applies the same reload algorithm. All earlier gated
observations are unchanged. The table, PC and balances recovered
at t are unchanged. Every subsequent gated observation follows the
chosen alternate on the single altered trajectory.

Flipping a decrement switches exits. At zero with equal exits a
saturating decrement and the zero exit yield the same configuration.
Flipping an increment suppresses its unit and still advances the PC.
Flipping HALT suppresses the immediate alarm and leaves the source
halted. In every case the next suffix check detects the edit and
selects fresh calibration on the changed row. An altered continuation
can have enormous delays. The one-scalar bound counts persistent
state variables, with no a priori limit on their numerical values.

## Verification and example

```sh
lake build Rule30.CompassGrowthCounterCursorTrack
python3 -m unittest discover -s tests -p 'test_compass_growth*.py'
python3 -m research compass_growth_counter_stored 1 1 --count 3
```

The example starts in label 0 with X=1 and Y=1. Label 0 is DECJZ X
with nonzero exit 0 and zero exit 1. Label 1 is HALT. The binary
input is `1011101111111011101011111101101`.

| Tick relative to the finite seed | PC | X | Y | Write | Alarm |
|---|---|---|---|---|---|
| 1 | 0 | 1 | 1 | 0 | off |
| 20412310228119060484 | 0 | 0 | 1 | 1 | off |
| 4780952992453649170438 | 1 | 0 | 1 | 1 | on |

Python skips stretches of pure decrements using the proved timing
law. It obtains exact clipped marker observations at the required
dates. It checks the altered instruction and reports `Deferred` with
the power for the first fresh calibration. Lean covers all future
observations including the complete altered trajectory. Physical
replay costs grow exponentially in the bit count. The tests also
check all 338 program and PC combinations on two labels at the
codec level, plus long arbitrary program records.

The optional native check builds a complete physical cone for the
one-label HALT program with both registers zero. The encoded seed
is at absolute marker tick 1,147,107. At the next physical tick an
alarm fires at the due observation. Editing the output at site −6
suppresses that alarm and selects calibration after 2²²⁹⁴²²⁰ ticks.

```sh
make orbit_fast
python3 -m research compass_growth_counter_stored 1 1 --full
```

## Lean entry points

The namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored`.

| Theorem | Guarantee |
|---|---|
| [lookup](../../../Rule30/CompassGrowthCounterStored.lean) | Recover the current typed finite program from the control digit |
| [prepare](../../../Rule30/CompassGrowthCounterStoredInput.lean) | One input map for all program sizes, tables and start states |
| [loop](../../../Rule30/CompassGrowthCounterStoredLoop.lean) | Table, balances, physical bit and next state at all visits |
| [switch](../../../Rule30/CompassGrowthCounterStoredSwitch.lean) | Both one-site alternatives continue on their own ordinary trajectory |
| [Clock.exact_dates](../../../Rule30/CompassGrowthCounterStoredTimer.lean) | Countdown zero exactly at scheduled ticks |
| [Clock.exact and Clock.equivalent](../../../Rule30/CompassGrowthCounterStoredClock.lean) | Gated alarm on every physical tick and source halting iff eventual gated alarm |
| [Clock.before and Clock.switch](../../../Rule30/CompassGrowthCounterStoredClockSwitch.lean) | Full raw trajectory with one edit and no countdown reset |
| [Clock.loaded](../../../Rule30/CompassGrowthCounterStoredClock.lean) and [Clock.built and Clock.record](../../../Rule30/CompassGrowthCounterStoredClockRun.lean) | Explicit finite crop streams and physical instruction readout |
| [small](../../../Rule30/CompassGrowthCounterCursorBound.lean) | Every ordinary reload is below 256 times the post-write span |
| [Clock.Cursor.local_step](../../../Rule30/CompassGrowthCounterCursor.lean) | Unit cursor movement between reloads |
| [Clock.Cursor.inside and Clock.Cursor.exact](../../../Rule30/CompassGrowthCounterCursorTrack.lean) | Cursor inside the physical endpoints and the all-tick alarm law |
