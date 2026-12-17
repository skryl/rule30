# Successive clock digits reach two moving wires

Start with one black cell. Two neighboring rays meet the expanding
left edge. They then supply one bit at a time to two adjacent target
rays. Each observed digit physically decides whether its target
changes on the next tick. That output is the next receiver's input
at exactly the same place and time.

**Every finite word occurs.** Choose any n. Far enough along this
single orbit, every group of 2ⁿ consecutive receivers gets every
n-bit word once. The output words also cover all possibilities once.
The incoming and outgoing words are related. They cannot be prescribed
independently.

**A single bit can control arbitrarily many writes.** For every n
there is a receiver where the n observed operations all preserve their
targets. One additional bit in the initial row makes all n operations
toggle their targets. A second experiment obtains the same change in
write decisions by restoring one generated bit, just after contact.
This does not imply that the two versions have the same old targets.

The [clock digits](../counter/README.md) and their
[raw update](../archive/README.md) were known. The new geometry places
a sequence of digit updates on the same four moving rays and exposes
a common control. A receiver that sees n settled digits can be very
far from the first one. This gives neither a program selecting
arbitrary writes at will nor a fixed halt alarm.

## Replay

```sh
python -m research.general.trace_shift.trace_shift
python -m research.general.trace_shift.trace_shift --contact 3192 --table
python -m unittest tests.python.general.test_trace_shift
lake build Rule30.TraceShiftBatch
```

The replay translates the launch site to 2k. The optional control is
then one literal at site 0. Take k = 3199, so the original seed is
a single one at 6398. The observations below use the original row,
the additional initial bit or a single diagnostic edit at tick 3200
and site 3200. The edit restores the bit previously present on the
same moving ray at tick 3199 and site 3199.

| Tick | Center site | Input on ordinary run | Ordinary write | With extra literal | With one edit |
|---:|---:|---:|---|---|---|
| 3200 | 3200 | 0 | 1 → 1 | 0 → 1 | 1 → 0 |
| 3203 | 3202 | 0 | 1 → 1 | 1 → 0 | 1 → 0 |
| 3213 | 3213 | 0 | 1 → 1 | 0 → 1 | 1 → 0 |
| 3399 | 3398 | 0 | 1 → 1 | 0 → 1 | 0 → 1 |

At tick t the three sites ending at center+1 give the old target,
control and data in that order. At tick t+1 the new target occupies
the center site. The update is `old XOR (control OR data)`. The replay
takes every tick in a frame moving east. The first four clock taps
are 3, 8, 29 and 400. The tests find them independently, check
ordinary coordinates on small inputs and compare all sixteen words.

## Where the signals travel

A ray r is site r+t at tick t. Use the untranslated seed at zero in
the formulas below. Receiver k uses rays r = −2k and r+1 for data
and the two rays r−2 and r−1 for targets. The leftmost high moving
west first meets the data pair at tick k.

For clock tap j, let s = j mod 2. At time k + floor(j/2) the data is
on ray r+s, the control is on r+s−1, and the target is on r+s−2.
The new bit on this last ray is the same digit entering receiver k+1.
Once tap j is settled the control is low at this observation. For the
first n taps, a sufficient k is `Counter.start n`, equal to
(j−1) · 2ⁿ⁻¹ for the last tap j when n is positive.

Each digit i complements under a delay 2ⁱ. Every lower digit stays
the same. Adding the fixed travel time of each digit preserves this
property. The resulting triangular table visits every word once.

Changing one cell on ray r complements that ray forever and
leaves r+1 unchanged. For s=1 this forces the control high. For s=0
it complements the data itself. In both cases every operation which
formerly kept the target now toggles it. The selected bit is available
as an initial literal or as the first write after contact. The latter
test uses only one intervention. The ordinary runs use none.

* [Locations and updates](../../../Rule30/TraceShiftEdge.lean),
  [order and single-digit changes](../../../Rule30/TraceShiftTransfer.lean)
* [Word coverage](../../../Rule30/TraceShiftResult.lean),
  [handoff and restoration](../../../Rule30/TraceShiftLatch.lean)
* [One shared control](../../../Rule30/TraceShiftControl.lean),
  [arbitrarily many write changes](../../../Rule30/TraceShiftBatch.lean)

## Why exact signal copying is restrictive

A separate theorem applies to **arbitrary** Rule 30 rows. The two
bits visible to rays at or below cut a are the cell at a+1 and
its OR with a+2. These are the complete inputs to the lower region.
Suppose the following hold for a ray separation d > 0 and delay T > 0.

1. At time T all rays at or below a equal the initial row translated
   by d from the east.
2. At every time n+T the two visible bits at a equal those at a+d
   at time n.

Then the whole half-row through a+d is temporally periodic in these
moving coordinates **from tick zero**, with period at most
T · 2^max(2T,d). A one-time pulse cannot reproduce its entire
response under these two conditions. Transmitting a logical bit
while changing the remaining pattern is allowed.

The [proof](../../../Rule30/TraceShiftClock.lean) first propagates
the translation through all lower cells. Each row then has a
[bounded spatial preperiod](../../../Rule30/TraceShiftReturn.lean).
Comparing it with a translated copy of itself removes that preperiod
because any difference would be carried beyond the bound.

There is also a [counting theorem](../../../Rule30/TraceShiftCapacity.lean).
Let a disturbance invade arbitrarily far into a periodic western
background. Space the cuts one spatial period apart, starting in the
untouched background. Discard all ticks before the first contact at
each pair. If the undisturbed clock has temporal period p, more than
M distinct effective histories are necessary among pM+1 consecutive
cuts. In fact, two contacts with the same clock phase have
[different subsequent histories](../../../Rule30/TraceShiftFront.lean).
This concerns the full sequences of effective bits, with no assertion
that the distinguishable information is independently writable.
