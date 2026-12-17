# A generated high carries the answer to a fixed detector

Start four Rule 30 runs with a common finite patch between a periodic
western wall and blank space to the east. Only **five adjacent sites**
vary. At offsets 3 through 7 from the moving wire's initial position,
in increasing site order, load

```text
b  b  b  ¬a  ¬b
```

Every slot is a literal. There is no computed result bit, online input
or running queue outside the automaton. The detector looks for `011`
at sites 0–2 at every tick. The [main theorem](../../../Rule30/BobbinContactResult.lean)
couples that alarm to the original five-rule source with tape `ab0`.

## Watch one moving site

Take `A = 312738069` and follow site `t − A` at tick `t`. On **all
four ordinary inputs** this cell holds NAND at ticks 278,390,528 and
289,400,576. On arrival at site zero it holds AND. Here are the
actual cells and first alarm times.

| Input | Five initial slots | Earlier cell | Later cell | Sites 0–2 at A | First 011 |
| --- | --- | ---: | ---: | --- | --- |
| 00 | 00011 | 1 | 1 | 011 | A |
| 01 | 11110 | 1 | 1 | 011 | A |
| 10 | 00001 | 1 | 1 | 011 | A |
| 11 | 11100 | 0 | 0 | 111 | never |

On 11 these dates are the actual [write and return](../../../Rule30/BobbinContactUse.lean)
of a generated high. At command ten the phase-zero rule appends
`10000`. The resulting tape at launch eleven is `00010000`. Its
new one occupies offset three. At launch fourteen the tape is
`10000`, with that one at the head. Both positions correspond to
rank fifteen in the binary clock, whose raw value is zero because of
the clock mask. The physical coordinates are −34,347,541 and
−23,337,493.

The other source queues have already exhausted by the earlier date.
Their raw cells have the same coordinates. They are **not** further
source commands. The [reader proof](../../../Rule30/BobbinContactClock.lean)
even shows that rank fifteen moves farther west when `a = 0`.

## Does the wire actually control the answer?

At the earlier tick, keep the eastern part of any one run. Replace the
wire cell by an arbitrary bit and everything west of it by an arbitrary
row. Resume Rule 30. The [transport proof](../../../Rule30/BobbinContactTransport.lean)
shows that the chosen bit appears at the later tick on the wire.
Through arrival, the first alarm occurs exactly at `A` if that bit
is one. With a zero there is no alarm through `A`. The same test works
at the later tick alone. Thus every eastern context from the table
uses the same signal. An [explicit splice](../../../Rule30/BobbinContactBridge.lean)
can take the western half from any of the other inputs.

On 11 a single flip anywhere on the wire between the two observations
also changes the head, excludes every parse with a leading one at the
specified time and produces the first physical `011` at `A`.
These interventions test causality only. The four ordinary runs use
no splices or edits. Continued silence on unaltered 11 follows from
the [western lock](../crossing/README.md).

## An input-controlled recurrence

For every tick let `x(t)` denote the moving wire cell. Its
[exact recurrence](../../../Rule30/BobbinContactOrbit.lean) is

```text
x(t + 8388608) = x(t) XOR a
```

The wire alternates between NAND and implication at successive
half-cycle visits to either observation phase. It carries the same
value at these visits when `a = 0`. One can add any multiple of
16,777,216 to `A` before loading the patch. The same two observations
repeat and the wire remains effective through the chosen arrival.
The [physical installation](../../../Rule30/BobbinContactInstall.lean)
has width `406 + 40 (A − 21)`. This is a large preparation cost.

The three-cell alarm runs autonomously. A separate timed reader still
recovers the unbounded 11 queue and chooses its observation dates
from the decoded tape. A single recurrent signal whose value controls
a halt decision does not establish an unbounded physical queue or a
universal source compiler.

## Replay

From the repository root run

```sh
python3 -m research.bobbin.contact.bobbin_contact
python3 -m research.bobbin.contact.bobbin_contact 11 --extra 7
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_contact.py' -v
lake build Rule30.BobbinContactResult
```

The [replay](bobbin_contact.py) starts with the actual 59 leading cells,
checks the complete half-cycle, then uses its XOR rule for the long
delays. That projection is sufficient through the arrival tick.
The [tests](../../../tests/python/bobbin/test_bobbin_contact.py) also
check launch times and the five varying input slots.
