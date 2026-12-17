# Two generated appends select a stationary halt alarm

For the cyclic tag program `(0100, 1000, 0000, 0010)`, a single
[simulation relation](../../../Rule30/CyclicScanHornSimulation.lean) covers an
infinite family of initial tapes. Two consecutive appends enter fixed
sites and return to the head behind an arbitrary number of older live
blocks. They control **early halt, late halt or indefinite survival**.
All four live input pairs use the same control at fixed lengths.

The observer watches site **−869** on every ordinary Rule 30 tick.
A fixed 4,096-tick word occurs exactly at the empty visits. A fixed
4,580-cell spatial word occurs at the same times. The detector needs
no queue decoder, position counter or external timing signal.

## An example

Take one older `0010` and no other waiting copies, so `p = 1, q = 0`.

| Pair ab | Initial tape | First empty source step | First alarm starts | First lost high |
|---|---|---:|---:|---:|
| 00 | 0010 0010 0010 | 24 | 295840 | 296326 |
| 01 | 0001 0010 0010 | 28 | 344988 | 345474 |
| 10 | 0010 0100 0010 | Never | None | None |
| 11 | 0001 0100 0010 | Never | None | None |

For `11`, the first two appends are `0010` and `1000`. At tick 98296
the queue is `0010 0010 1000`, including the older block first.
**Clear only site +5 at that tick.** The held second append becomes
`0000`. The older block still reads `0010`, followed by `0010` and
`0000`. The sensor now loses a high at 345474 and once per empty
visit thereafter.

Instead start with `00` and raise only site +7 at tick 98296. This
changes the earlier of the two appends from `0000` to `0010`. The
empty time moves from 24 to 28 source steps. In both experiments the
entire sensor trace, including every tick before the edit, equals
the ordinary `01` trace. The edits are causal diagnostics. No edit
or intervention is needed in the ordinary execution.

## Source family

Group the input into blocks of four. For any nonnegative `p,q` use

```
B(b) A(a) 0010^p D(b)^q
B(b) = 00(!b)b        D(b) = 00b0
A(a) = 0a(!a)0        H(a) = a000
```

Here the powers repeat entire blocks. The five possible groups evolve
as follows under four real cyclic-tag deletions.

| Deleted | Appended |
|---|---|
| 0000 | Nothing |
| 1000 | 0100 |
| 0100 | 1000 |
| 0010 | 0000 |
| 0001 | 0010 |

The first two visits append `D(b)` and `H(a)`. All `p` earlier
`0010` blocks append `0000`, and each of the `q` earlier copies of
`D(b)` appends `0000` exactly when b is high. The generated `D(b)`
is read at visit `p+q+2`, then `H(a)` at `p+q+3`.
There are now `p + b(q+1)` four-zero blocks and, when a is high,
a surviving `0100` which cycles with `1000` forever.
[Horn.empty](../../../Rule30/CyclicScanHornEnding.lean) proves exact emptiness
at every source step, including steps inside a group.

One source step occupies 12,287 ticks. A visit to the next group takes
49,148 ticks. For `a = 0` the first empty visit is

```
early = 2p + q + 4      if b = 0
late  = 2p + 2q + 5     if b = 1
```

The dates differ by `q+1` visits. At every empty visit `j`, the
detector word starts at tick `49148 j + 952` and the missing high
occurs at `49148 j + 1438`. [Ready.exact](../../../Rule30/CyclicScanHornAlarm.lean)
proves these are the only differences from either surviving input's
heartbeat, over all time.

## Where the two writes happen

At visit `j`, take the ordinary row at `49148 j`. Initially +7 is
`!b`. At visit 1, +7 becomes b and +5 is `!a`. At visit 2, +5
becomes a and +7 still holds b. The complete generated words occupy
the following raw sites in source order.

| Word | First appears | Sites | Returns to head |
|---|---:|---|---:|
| D(b) | 1 | −6, −5, +7, −4 | p+q+2 |
| H(a) | 2 | +5, −6, −5, −4 | p+q+3 |

[Ready.returned](../../../Rule30/CyclicScanHornOccupied.lean) proves both
equalities on the same continuous orbit. [Ready.word](../../../Rule30/CyclicScanHornRead.lean)
gives every other head from four cells, using the fixed program position
to select the sites. At visit offset 1009, site −529 distinguishes a
live `0000` from emptiness. These measurements check the computation.
The alarm matches every tick independently.

For every visit from 2 through `early−1`, the two single-site changes
described above are possible. [Horn.single](../../../Rule30/CyclicScanHornEdit.lean)
checks the surviving packet and every unread instruction. [Horn.switch](../../../Rule30/CyclicScanHornTrigger.lean)
covers windows crossing the edit. Its companion `feedback` checks
the complete changed words, all `p` intervening live reads, and the two
later head measurements for the visit-2 edit.

## Hardware, scope and replay

The [nine-phase return](../../hidden_tile/holly_nine_return/README.md) supplies the
stationary register and [detector](../../hidden_tile/holly_nine_countdown/README.md).
Six compact moves each use one probe and three quiet instructions.
The west depends on `p,q` alone and is ultimately periodic. It sets
the available intervals for the branch and the end of the delay.
Only the live phase decides whether either opportunity loses a high.
The initial pair is encoded by one of four packet words on the right.

The two lengths are part of the fixed installation. The repeated
older blocks are represented by those lengths and a single shared
value b. For `q = 0`, the visit-2 change to +7 changes only the first
pending word. For `q > 0`, it also changes the shared representation
of the `q` earlier copies. The +5 change preserves all earlier blocks
for every `p,q`. There is no independently writable unbounded queue.
The simulation is restricted to this source family and establishes no
universality result.

```sh
lake build Rule30.CyclicScanHornTrigger
make orbit_fast preload_fast
python3 -m research cyclic_scan_horn 1 0 11
python3 -m research cyclic_scan_horn 1 0 11 --edit 2
python3 -m research cyclic_scan_horn 1 0 00 --edit 2
python3 -m unittest discover -s tests -p test_cyclic_scan_horn.py -v
```

The raw replay samples every tick of the sensor through a finite horizon.
It also checks each visit, four-bit head and occupancy marker, and checks
the spatial pattern at all launch offsets. The Lean argument excludes
spurious spatial and vertical matches at every other time.
