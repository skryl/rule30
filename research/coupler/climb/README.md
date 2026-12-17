# A selectable one-bit return after fresh Canal links

One ordinary Rule 30 row can turn a bit generated at a prepared time
into a fixed local alarm. Choose which bit value should sound the alarm.
Both outcomes hold for **every** continuation east of the input bit.

## Contact

Take the phase-0 Canal medium through station b and the
[Climb header](../../../Rule30/CanalClimbTable.lean) on its next 93 sites.
Write a 30-bit word at b+94 through b+123, low bit first. No cells
beyond b+124 have to be prepared.

| Word | b+124 low | b+124 high |
|---|---|---|
| `0x2170` | Send | Lock |
| `0x2770` | Lock | Send |

Send means the first `01` on b,b+1 occurs 310 ticks later, accompanied
by the standard `0xADB` packet. Lock means no report ever occurs there
or at any earlier western station. A closed set is reached by tick 357.
[Lean checks the two branches](../../../Rule30/CouplerClimbGate.lean) using
[transition tables](../../../Rule30/CouplerClimbTable.lean) that consider both
values of every fresh eastern bit. The two control settings share their
send certificate after 16 ticks and likewise share a lock certificate.

## One fixed detector

For n ≥ 0 the initial strip prepares three fresh links every 16 ticks.
After 16n ticks the decision point is b = 123n. An accepted bit sends
a packet back across all 3n links at 129 ticks per link. The [first
report at site 0](../../../Rule30/CouplerClimbAlarm.lean) occurs at

    T = 16n + 310 + 129 · 3n = 403n + 310.

Read either vertical word on every tick, from the start. The first
`000` at site 0 ends at T+1, or the first `00` at site −7 ends at T+14.
The rejected bit prevents both words forever. No date or external phase
comparison enters the detector.

[Two installation theorems](../../../Rule30/CouplerClimbSource.lean) address
different sources of the bit.

* `live` fits a western strip to any running source. At tick u ≤ 16n,
  all sites strictly east of 107n+123+u agree with that source.
  The decision uses its actual bit at site 123n+124 at tick 16n.
  The fitted strip can depend on earlier boundary values of the source.
* `Fixed.detector` fixes the entire initial row through site 139n+123
  independently of the next bit or any sites beyond it. The next bit,
  at 139n+124, travels west at one cell per tick to reach the contact.
  This supplies a common installation for both outcomes.

In both cases n is fixed when preparing the row. The construction still
needs a way to respond to a halt at an unknown time. It does not turn an
arbitrary cyclic tag computation into an undecidable alarm problem.

[Tests](../../../tests/python/coupler/test_coupler_climb.py) exercise both polarities on fixed
and evolving sources, replay the alarms, and reproduce the two tables.
Run `python3 -m unittest discover -s tests -p 'test_coupler_climb.py'`.
