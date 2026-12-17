# Raw carry gates on the marked counter

The [binary counter](../probe_counter/README.md) supports a
two-bit gate at every depth, a concrete nonlinear register whose
three cells can be edited independently, and a stationary detector
of a retained output. Ray `j` means site `j+t` at tick `t` before
a possible overall translation. An opening interval is 64,640
ordinary Rule 30 steps.

## A shared wire at every depth

Let `P=8·2^k`, `J=tap(k)` and `K=tap(k+1)`. Look at the actual
two cells every P opening intervals while the geometric countdown
allows. With `j=x[J]`, `q=x[K]`, they update by

```
j' = NOT j
q' = q XOR j XOR c
```

The polarity c is constant along this sequence. Indeed j toggles
after P intervals and q after 2P. Thus the change in q complements
after P, exactly as j does. The integer `j+2q` therefore counts
up modulo four if c is zero, down if c is one. All four input
pairs occur within four samples. From age zero the first two
raw pairs give these sequences.

| Rays | Interval in openings | Values |
| --- | ---: | --- |
| −12, −16 | 8 | 0, 1, 2, 3, 0 |
| −16, −17 | 16 | 0, 3, 2, 1, 0 |

At every depth the upper digit of one pair is the lower digit of
the next. `Live.chain` follows the first gate for P openings,
then starts the second gate on the actual row just written. These
laws read the raw cells directly. They hold on the unedited orbit
and require no mask decoder. They do not imply that arbitrary
intervening helper cells can be edited independently.

## Three independent physical bits

At ages 6 modulo 8, rays −12, −16 and −17 can be set independently.
Call their bits u, v and w. The other twelve cells in the interval
from −17 through −3 are fixed. The 15-bit word, with bit zero on
ray −17, is `31320+32u+2v+w`. Append the standard zero-header
geometric input of distance n starting at ray −2. All cells
below −17 may be chosen freely.

At tick 21, rays −17 through −15 hold `w, v XOR NOT u, NOT u`.
One actual local rule evaluation writes `w XOR (NOT u OR v)` at
ray −17. Even when n is zero these early values are valid. With
at least eight openings left, the complete return at tick 517,120
has distance n−8 and exactly the original layout, with

```
u' = NOT u
v' = v XOR NOT u
w' = w XOR (NOT u OR v)
```

The two upper bits v′ and w′ are the physical writes from ticks
21 and 22. Replace either or both bits at rays −16 and −17 on
tick 21. The actual new ray −16 and the result of the next
Rule 30 update at ray −17 are still retained at the return.
Changing just ray −16 inverts w′ exactly when u is true.

## A stationary branch using the retained bit

Start at the tick-21 phase, with the west side occupied by a
common Five receiver. Rays −17 through −12 are

```
1, b, NOT u, 0, NOT u, NOT u
```

All remaining cells are independent of u and b. At tick one,
ray −17 holds `out = u AND NOT b`. The initial one at −17
shields the receiver below it. Changing b is a single-site edit.
The same detector on physical sites −64 through 72 fires exactly
at the fixed date if out is true, and never fires if out is false.
At tick 517,099 the restored register is `(NOT u, b, out)` with
any requested remaining distance n.

The Python replay uses the shorter checked Five guard, as in
the [observed counter](../probe_observed/README.md). Its data
site is 1506, its enable cells are 1507, 1509 and 1510, and its
detector date is 3254. The Lean construction uses the uniform
guard and proves the all-time exclusion. The two programs share
the logical result and the physical return time.

## Verification

```sh
lake build Rule30.DoubleTapeProbeLogicContact
make orbit_fast
python3 -B -m unittest discover -s tests -p test_double_tape_probe_logic.py
python3 -B -m research double_tape_probe_logic --ripple 0 --full
```

The namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter`.
The general results are `Band.ripple`, `Band.count`, `Live.allPairs`
and `Live.chain`. `Columns.snapshot` checks temporal columns for
827,392 ticks including their wrap. `tap.concrete` identifies the
first three tap locations. `Panel.Ready.band` ties all eight settings
to the growing clock. `Panel.Ready.logic`, `Panel.Ready.sensitive`,
`Panel.Ready.retain` and `Panel.Ready.intervene` cover the nonlinear
gate. `Panel.Contact.board.shared`, `.single` and `.enable` give
the detector, retention and exact edit sites.

The gate can repeat while distance remains. The alarm observes a
single contact. Independent rearming of the geometric input and
reusable instruction selection remain open.
