# One column reports whether a generated tape empties

For the cyclic tag program **(11, 00)** and **every finite binary input**,
a single ordinary Rule 30 orbit gives the following.

* An unbounded number of independently chosen appendants can wait on
  the same row. The next tape is present simultaneously before any
  of its occupied slots reach the station.
* **Site −2** reads that whole generated tape in FIFO order. Each
  occupied slot supplies two successive letters six ticks apart.
  A nearby reaction exposes the following tape.
* At **site −13**, the temporal word **0001000** occurs if and only
  if the source empties. The test needs no input length, phase,
  appointment list or time limit. A separate simultaneous 13-cell
  test works on the very same orbit.

[Column.correct](../../../Rule30/CyclicScanColumnEnd.lean) is the all-input
single-site theorem. [certificate](../../../Rule30/CyclicScanSimulation.lean)
is a positive-duration `CTS.Certificate` for the spatial alarm,
with one encoding and one detector. [fifo](../../../Rule30/CyclicScanFIFO.lean)
and [head](../../../Rule30/CyclicScanHeads.lean) identify the generated words
and the raw reads. This specific program has simple source dynamics.
The construction does not implement an unbounded number of new rounds.

## Replay

```sh
make hidden_tile_pin orbit_fast
python3 -m research cyclic_scan 011 --flip 2
python3 -m research cyclic_scan 011 --replace 2 --after
python3 -m research cyclic_scan 0101
python3 -m unittest discover -s tests -p test_cyclic_scan.py -v
lake build Rule30.CyclicScanReplace
```

For **011**, a 00 and a 11 wait together at tick 80. The word 0011
is visible at site −2 on ticks 1525, 1531, 15091 and 15097.
Phase one is next, so the returned 11 emits 0011. This tape persists
in the source and both alarms remain quiet forever. The input **0101**
instead writes 0000 and consumes the whole tape. Its first spatial
report is on tick 29818. The seven-bit word starts at site −13 on
tick 29860, ending on 29866.

The [runner](cyclic_scan.py) samples every tick in the fixed window
from −13 through 11. Additional diagnostic windows depend on length.
The separate source calculation runs after the orbit is observed.
The [tests](../../../tests/python/cyclic/test_cyclic_scan.py) include a cell-by-cell replay
of the empty input and all four record variants, plus full cones for
all inputs through four bits with the fast helpers installed. Permanent
exclusion on negative inputs is a Lean theorem.

## What the source does

Delete the first letter. If it was one, append the current pair.
Alternate between 11 and 00 after every deletion. An empty tape is
absorbing. Group the original letters in pairs (a,b), starting with
the first letter. A final lone a has an inactive b slot.

| Original pair | Tape from those letters after one pass | Contribution after another pass |
| --- | --- | --- |
| 00 | empty | empty |
| 01 | 00 | empty |
| 10 | 11 | 1100 or 0011 |
| 11 | 1100 | 1100 or 0011 |

Use 1100 in the last column for even input length and 0011 for odd.
In both cases the resulting full tape repeats after another complete
source pass. It is empty exactly when all a letters were zero.
[rounds](../../../Rule30/CyclicScanSource.lean) and [stops](../../../Rule30/CyclicScanCorrect.lean)
derive these facts from the ordinary single-letter transition.
Neither the encoder nor either alarm evaluates this source criterion.

## One bank, first idle and then active

The [translated bank](../bank/README.md) cannot give an all-input
local verdict because any bounded event there depends on only a
bounded piece of the initial data. Here the western transport uses
the [HiddenTile.Balance](../../hidden_tile/balance/README.md) pulse and its two
828-cell speed choices. An active pulse eventually crosses every
record. Before that happens, the record circulates with period 17
in coordinates moving one cell east per tick.

Let m be the ceiling of half the input length. Use a guard of 3m
zero packets. Then, from east to west, each original pair occupies
17 packets in the following order.

```text
a, b, complement of b, nine copies of a, five zeros
```

A packet is one 828-site piece sequence. A record spans 14076 sites.
Each input letter changes its own fixed set of packets, disjoint from
the other letters' supports. The b and complement-of-b contributions
give constant total travel time. The a packets add 170 ticks when a
is one. This is a physical delay caused by traversal. The seed simply
copies the packet words and never sums the delays.

The outer periods are 2 and 26 for all inputs. The patch starts at
−4D−8 and ends just before 324+2263m, with D = 1394+14297m. A common
inverse stripe for each length depends only on D. The first occurrence
of the spatial word **0010101101010** at sites **−12 through 0**
is on tick R = 1224+14297m on the halting branch. If any high choice
causes a delay, the western stripe blocks that observation forever.
[alarm and first](../../../Rule30/CyclicScanAlarm.lean) prove both cases.

The temporal test has its own exclusion proof.
[Column.exclude](../../../Rule30/CyclicScanColumn.lean) checks all possible
13-site initial cones of a seven-tick vertical sample within idle
pieces or crossing any join. [Column.silent](../../../Rule30/CyclicScanColumnEnd.lean)
also checks the last 18 ticks before the stripe and the infinite tail.
On a positive trial, [Column.pulse](../../../Rule30/CyclicScanColumnEnd.lean)
supplies a match starting at R+42. Later matches are possible.
The individual columns vary with the data, so the common-trace
premise in [Station capacity](../../general/station_capacity/README.md) does not apply.

## Writes and later reads

Number the pairs from zero. For pair i put T = 221m+14076i+573
and J = −2−T. Read the two original bits at ticks 34i and 34i+17
on moving rays J+16 and J−501 respectively. A ray j denotes
ordinary site j+t at tick t. Omit the last low read for odd length.

| Tick | Ordinary sites | Contents |
| --- | --- | --- |
| 0 | J+12 through J+14 | 111 for both a choices |
| 0 | J−498 through J−496 | 010 for both b choices |
| 12 and again at F = 34m+12 | J+t through J+t+2 | a,a,a |
| 12 and again at F | J+t−510 through J+t−508 | 0,0,b |
| T | −2, −1, 0 | a,a,a |
| T+510 | −2, −1, 0 | 0,0,b |

The three cells are two data bits and an occupancy flag. All the
writes at F are later than the original input reads. Empty slots
are physical gaps. The first generated word can be longer than
the original. For input 1111 it has eight letters.

For either arrival t, an occupied slot yields its letters at site −2
on t and t+6. At t+6 the bit at site 4 is zero exactly for an active
high slot. In that case sites 4 through 11 read **01110011**.
Sites 6 through 9 give 1100 and sites 8 through 11 give 0011.
Both are literal adjacent bits. The source phase determines which
window represents its tape. A one at site 4 leaves the slot unused.

This second-generation layout is interleaved in time. It need not
wait for every first-generation input to pass. The geometric head
dates and validity marks describe the representation and the
simulation proof. No external mechanism feeds these observations back
into the evolution. The two halting tests watch every tick.

After these reads, an active front reaches the start of record i on
tick 68+2142m+12155i+170h, where h counts the high ones in earlier
records. [crossed](../../../Rule30/CyclicScanTape.lean) gives the actual pulse
at each crossing and the intact remaining suffix. The dormant-memory
bound [clearance](../../../Rule30/CyclicScanTape.lean) covers both slot reads
and their six-tick reactions, independently of previous choices.

## Two different causal tests

1. At tick F, flip the first already written letter of either slot.
   [switched](../../../Rule30/CyclicScanSwitch.lean) proves that site −2
   changes on arrival. Six ticks later site 4 changes and all
   material to its east, including both four-letter windows, is
   untouched. For input 011, flip site **−15013 at tick 80**.
   The arrival at 15091 changes from 111 to 011 and the gate
   at 15097 changes from zero to one. This deletes the selected
   second-generation output. The corrupted record need not produce
   the opposite final alarm.
2. For a legal alternative continuation, replace a **whole pending
   record** by its alternative circulating phase. [replace and reset](../../../Rule30/CyclicScanReplace.lean)
   prove exact equality of the entire following orbit and the
   corresponding change to both eventual tests. This works even at
   T+516, just after both local reactions. In the 011 example, at
   tick 15607 switch the final high choice to zero. This changes
   1390 cells within the record beginning at −12897. The later
   spatial and vertical reports now occur at 29818 and 29860.

The ordinary experiments have no edits. The second diagnostic
shows why the distinction matters. The final alarm uses the active
scan of the same pending records. A fresh physical path from the
site-4 choices to that scan has not been proved.

## Remaining gap

After the two materialized passes the nonhalting branch of the
abstract simulation relates a periodic source to a permanently
quiet orbit. No further serial physical heads are asserted there.
The construction would need to supply fresh records for indefinitely
many rounds and route new letters back into them. The result supplies
a fixed halting event for this particular decidable program.
