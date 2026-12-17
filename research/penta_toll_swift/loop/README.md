# Physical eastern returns on the Swift receiver

This is a smaller test of the open copying condition in
[PENTA_TOLL_SWIFT_BOOT.md](../boot/README.md).
In these experiments the controller is fixed before the run. The
first bit is a literal site at time zero. Subsequent inputs are
ordinary Rule 30 values at the same site. Every row has a
common western preparation for its controller and a blank right
background after the finite input.

Lean proves the controller, light cones, timings and dependence on
the physical contacts. The tables below are **finite raw orbit
measurements**. Lean does not evaluate the million-tick cones.
None of these tables establishes unbounded FIFO operation.

A [shorter one-turn receiver](../solo/README.md) gives
A, B, A, B directly at site 220 for all four independent two-cell
inputs. It also gives three complete rotations with the second bit
fixed. The entire eastern memory never repeats on these finite inputs.

## A holder, protected reset and a terminal comparison

`Boot.Loop.result` applies to every bit b at site 220 and every
finite word w starting at 221. Write A and B for the later values
at site 220 at times 834444 and 1251666.

| Tick | Site | Value |
| --- | --- | --- |
| 0 | 220 | b |
| 349, 352, 69889 | −1 | b at each contact |
| 344 + 139074r | 4 | b |
| 417566 + 139074r | 4 | 0 |
| 834788 + 139074r | 4 | A |
| 904333 | −1 | A |
| 1252010 + 139074r | 4 | B |

Here r takes the values 0, 1 and 2. The fixed 39-tap detector is
equivalent to the spatial plate at every tick. Its sole possible
start time is 1263245, and it fires then exactly when AB = 01.
At the reset time 417566, both initial b values give exactly the
same row through site 7, including the whole protected packet.
`Loop.path` proves that if A changes, a chain of actual differing
cells from 220 to the new 220 passes through some site between 8
and 417098 at this reset.

The following four rows vary only the two indicated physical cells.
All sites strictly east of 220 except 226 start low.

| b at 220 | c at 226 | AB | Alarm |
| --- | --- | --- | --- |
| 0 | 0 | 11 | absent |
| 1 | 0 | 01 | 1263245 |
| 0 | 1 | 01 | 1263245 |
| 1 | 1 | 11 | absent |

Thus a fixed high at 226 gives positive transfer. Removing that
single high inverts the returned bit. `Boot.Loop.Check` names the
eight contact equalities, and `Loop.xor` and `Loop.halting` prove
their consequences for detection and the small positive-counter
XOR program `Ring.test`. The proof keeps those eight equalities as
explicit premises. `Loop.finite` shows that a bounded western
construction suffices for both readings.

## Repeating the six slots

`Boot.Cycle` repeats the three emitting slots and three reset slots
indefinitely. `Cycle.first` proves equality with the comparator's
first pickup. Subsequent slots now use this same six-slot program,
without the terminal comparison. Write D = 834444. At time Dn the
pickup is site 220, even for n = 0. At 349 + Dn the lamp at −1
reports that bit. At 417566 + Dn all sites through 7 are common
to all inputs and all cycle indices. `Cycle.loop` and
`Cycle.transport` relate a finite run of successful copies to the
raw taps and prove a causal path through the unprotected east at
each intervening reset.

| Initial high sites beyond 220 | b = 0 at times 0, D, 2D | b = 1 at times 0, D, 2D |
| --- | --- | --- |
| none | 011 | 101 |
| 226 | 001 | 111 |

The correction at 226 copies both inputs once. The low input
fails on the second identical cycle. This control tests why a
single returning example is insufficient.

An exhaustive low-input test varied all six cells 221 through 226.
With bit 0 at site 221, the only masks returning low on the first
cycle were 15, 23, 31, 32, 33, 47, 55 and 56. All eight returned
high on the next cycle. This rules out two consecutive copies
for every such six-site word on this reset schedule. The remaining
58 rows require only the first cycle to reject. `Cycle.Scan` states
exactly these finite observations, and `Cycle.reject` proves the
conditional exclusion for all longer horizons.

## The full physical state at a pickup

`Boot.Attach.pickup` identifies the whole row at an open pickup
on **any** Boot program. Its western part through site 219 depends
only on the future supply and the outgoing phase. The proof uses
the fixed 279 cells at sites −59 through 219 and reverses 149
moving frames using the two boundary cells at each tick. This
fixes the rest of the western half-line.

For the repeating programs here the phase stays low. At each
pickup, all data-dependent memory is therefore in the actual
eastern half-row beginning at site 220. `Attach.Closed.orbit`
proves that iterating the map obtained by extending this half-row
with the fixed west, evolving for one cycle and reading back the
east gives exactly the successive snapshots on the original
orbit. This applies to arbitrary eastern half-rows. The fixed
receiver encodings use finite words with a zero exterior.

## Open pickup on every group

`Boot.FIFO` repeats the same three slots with no protected reset.
Put G = 417222. On sweep j, site 220 at Gj is the raw pickup.
Site 4 at 344 + Gj + 139074r holds the same bit for r = 0, 1, 2.
At site −1 the oneLow program emits it at 69889 + Gj. The triple
program also emits it at 349 + Gj and 352 + Gj. All other
designated taps in this group stay low.

For initial depth d > 0, the attachment test compares outgoing
lamp k with pickup d+k. `FIFO.causality` proves strict temporal
separation. `FIFO.check_iff` replaces any finite number of these
tests with site-220 samples in a finite cone. `FIFO.Attached.fifo`
computes the pending queue from the initial d pickups and the
already emitted lamps. Its head is the actual next pickup. Its
length after j sweeps is d for oneLow and d+2j for triple. The
queue includes every low bit. This theorem assumes successful
comparisons up to the cut under discussion.

The following raw oneLow measurements read site 220 at 0, G, 2G
and 3G. At every boundary the 564 cells immediately to the west,
the resulting packet, all three holds and all nine lamp contacts
per completed group are also checked against the controller.

| Common high sites beyond 220 | Initial 0 | Initial 1 |
| --- | --- | --- |
| none | 0100 | 1111 |
| 224 | 0001 | 1111 |
| 225 | 0001 | 1011 |
| 233 | 0101 | 1111 |
| 233 and 245 | 0000 | 1111 |

With depth one, the last row gives three consecutive copies for
both inputs. At depth two, select B = 0 with site 225 or B = 1
with site 233. For either A at 220 this gives A,B,A,1. In
particular all four initial pairs return A at 2G. At time G,
the entire half-row through site 220 is identical for both
values of A. `FIFO.Across.path` proves that A must be preserved
through some physical site between 221 and 417442 and must
influence the next pickup. The next return at 3G succeeds for
B = 1 and fails for B = 0. `FIFO.Across` and `FIFO.EchoTest`
keep the raw table assumptions separate from these proofs.

For the oneLow receiver, the scan of blank east and each single
high from site 221 through 254 gives 35 cases. Only 224 supplies
two depth-one copies for both inputs. At depth two only 225
passes A,0,A for both inputs. Blank east and markers 231, 233,
235, 245 and 253 pass A,1,A. Of those six cases, only 233, 235,
245 and 253 also return the second 1. No case returns A,0,A,0
for both inputs.

There is also a finite two-return encoding for all four pairs
on this same oneLow receiver. For 00 use the high pair 233 and
245, for 10 use 225 and 236, and for either 01 or 11 use 233.
These choices give 0000, 1010, 0101 and 1111 respectively.
The two B = 0 cases use different eastern words depending on A.
Their raw agreement with the FIFO equations alone does not show
independent storage of A across the second B = 0 pickup.

## Shorter contact tests

`Boot.Remote` starts at a reset packet. Its pickups at site 220
are at 416878 and 834100. The outgoing lamp at site −1 at 486767
reports the first bit. The alarm at 845679 tests 01. The raw
readings for blank east, a single high at 9, and a single high at
150000 are respectively 01, 10 and 11. Separate diagnostic runs
invert the first pickup just after reading it. For blank east and
site 9 this also reverses the second raw value. These interventions
are controls only.

`Boot.Send.restart` reconstructs the entire row at the first reset
after adding one emitting group ahead of this receiver. It needs
417222 plus the original eastern input length in sites beyond the
protected packet. `Boot.Send.transfer` reduces equality to the
first later pickup to a single finite site test. All the programs
here retain the same duration of 139074 ticks per slot and 417222
ticks per group.

## Replay

Build `orbit_fast` and `preload_fast` as in the main handoff before
running these exact light cones.

```sh
python3 -m research penta_toll_swift_boot_remote
python3 -m research penta_toll_swift_boot_remote 9
python3 -m research penta_toll_swift_boot_remote 150000
python3 -m research penta_toll_swift_boot_remote 9 --flip 1
python3 -m research penta_toll_swift_boot --tail 01 --open-start
python3 -m research penta_toll_swift_boot_loop --full --tail 000001
python3 -m research penta_toll_swift_boot_loop --full --tail 000000
python3 -m research penta_toll_swift_boot_loop --cycles 2 --tail 000001
python3 -m research penta_toll_swift_boot_loop --cycles 2 --tail 000000
python3 -m research penta_toll_swift_boot_loop --scan 6
python3 -m research penta_toll_swift_boot_fifo 233 245 --depth 1
python3 -m research penta_toll_swift_boot_fifo 225
python3 -m research penta_toll_swift_boot_fifo 233
python3 -m research penta_toll_swift_boot_fifo 225 236
python3 -m research penta_toll_swift_boot_fifo --markers 254
```
