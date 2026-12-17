# Counterpoint

Two independent input cells select one of four ordinary Rule 30 runs.
The marked runs have **different first mark times** and send packets over
the same last 90 links. Site zero detects either one by its first three
consecutive zeros. The control inputs include an endless productive loop.
The same detector stays quiet forever on that input.

This is a fixed, searched, four-input example. The two marked histories
were known during the search. It does not handle a mark at an arbitrary
future command or prove universality.

## What the program does

Use cyclic appendants `(01, 1, ε)`. On each command remove the first
symbol, append the current word only for a 1, then advance the phase.
The signal means **phase 2 with head 1**. Merely emptying the tape does
not count. Commands and phases are numbered from zero.

| Input | Tape at the start of successive commands | First mark | First 000 at site 0 |
|---|---|---|---|
| 00 | 00 → 0 → ε | none | never |
| 01 | 01 → 1 → 1 → ε | command 2, tick 42 | 13363 + 129n |
| 10 | 10 → 001 → 01 → 1 → 01 → 1 → ε | command 5, tick 550 | 14585 + 129n |
| 11 | 11 → 101 → 011 → 11 → … | none | never |

On 10 the first visit to phase 2 at tick 94 sees a 0. The later visit
sees a newly generated 1. On 11 each lap makes two real appends and
misses at phase 2. The unbounded part of that source simulation uses the
external Binary reader. We only establish a full literal tape at every
command through the mark for the two marked runs. In particular the
logical 101 on 11 at tick 82 does not equal its three raw tap readings.

## Installation and return

Choose any integer n ≥ 0. Place station n at B = 41n. From B westward
use phase zero of the [Canal medium](../overview/README.md) at B. Place a
3,937-bit word east of B with bit 0 at B+1. Leave the remaining eastern
tail blank. Both periodic tails and the lower 3,917 bits are independent
of the input. Only B+3931 (first bit) and B+3929 (second bit) vary.
The three program cells at B+3935 through B+3937 read 011.

For a compact way to reproduce the 3,917-bit constant, put 108 complete
41-site chunks of the continued medium at tick 550 at the low end of a
word. Follow them with the 39-bit value `0x781551329c` and the top
word `walk(0xda06e, 550)`, where one co-moving step is
`x ^ ((x >> 1) | (x >> 2))`. Undo 550 Rule 30 steps from the zero east
tail using left permutivity. Drop the lowest 550 bits, then keep 3,917.
The runner checks that this equals the fixed literal in
[Field](../../../Rule30/WatchHeadCanalCounterpointField.lean). This inverse
computation constructs the constant once. No runtime intervention or
knowledge of the actual input's halting time is used to run a board.

| Input | Certified endpoint | Passage at station n+90 |
|---|---|---|
| 00 | permanent lock at n+93, tick 600 | none |
| 01 | packet at n+90, tick 1752 | 1752 |
| 10 | packet at n+108, tick 652 | 2974 |
| 11 | permanent lock at n+92, tick 937 | none |

Here a packet means a checked 16-cell word with the requisite western
substrate and phase. Every 129 ticks it regenerates 41 sites farther
west. Both marked runs share the last n+90 links. Their passages at
any common station are 1,222 ticks apart. The receiver is fixed at
absolute site zero, irrespective of n. Before the first break it sees
the normal period-13 trace. On the break tick all these tests agree
for the first time.

* Three consecutive zeros at site zero.
* Two zeros there nine ticks apart.
* A mismatch at that site with the value 13 ticks earlier.
* The spatial word 0010 at sites −3 through 0.

The launch and station times are for verification. The three-zero
detector has no time or phase input. A first alarm proves reachability.
Later repetitions after the break are immaterial.

## Did the intermediate data matter?

The following experiments replay fresh copies with selected cells
forced at specified times. No such writes occur in the four ordinary
runs. Entries within a row follow logical tape order. Add B to all sites.

| Input | Tick | Sites | Natural values |
|---|---|---|---|
| 01 | 6 | 3935 | 1 |
| 01 | 42 | 3970 | 1 |
| 10 | 82 | 4011, 4010, 4003 | 001 |
| 10 | 94 | 4022, 4015 | 01 |
| 10 | 118 | 4039 | 1 |
| 10 | 454 | 4374, 4372 | 01 |
| 10 | 550 | 4468 | 1 |

Of all four assignments on 01 only 11 passes. Of all 512 on 10 only
001011011 passes. For 60 of the 64 six-bit prefixes through tick 118
the clock stays intact even if every cell strictly east of B+4371 can
be replaced at every tick from 454 on. The four exceptions to that
stronger proof are prefixes 11, 39, 50 and 51 in decimal. The full
nine-bit result still applies to them.

A second experiment forces the same pair of sites on all four boards.
Write u at (42, B+3970) and v at (550, B+4468).

| Input | Alarm condition in this experiment |
|---|---|
| 00 | never |
| 01 | u |
| 10 | u and v |
| 11 | complement of u |

Both 10 and 11 have natural values (1, 1) at those two locations. Reading
that pair alone cannot decide the mark. Forcing u low on 11 even creates
a spurious alarm. These are perturbations of the physical run, without
a guarantee that each edited board still simulates the same source.

## Mistimed readings

[Mirage](../../../Rule30/WatchHeadCanalCounterpointMirage.lean) proves infinitely many
valid marked parses on the productive negative **between** actual command
launches. With j ≥ 0, both rows below parse at rank 3j+2.

| Rule 30 tick | Parsed tape |
|---|---|
| 2(36 · 2^(3j) − 17) | 1 |
| 2(292 · 2^(3j) − 17) | 11000 |

The second family includes tick 550. Taking j divisible by four preserves
the same period-13 phase for arbitrarily late examples. The true command
sequence never reports a mark on this board. A parse here refers to the
Binary reader. The shared physical probe at B+4468 is the late positive
input's last tap, independent of the rank of any parse on 11.

There is another caution on 10. At tick 46 a singleton 1 parses at rank
2 with a literal high at B+3974 during the very first append. It is not
a real command. Forcing just that high low keeps the receiver quiet
forever. Thus even spurious parses can involve cells needed for later
success. The proof establishes the correct first alarm for the ordinary
runs, without showing that the board independently rejects each false
parse or stays available to an unknown future mark. In particular the
permanent lock on 11 closes the path at a finite time.

## Reproduction

```sh
python -m research watch_head_canal_counterpoint 1 --all
python -m unittest discover -s tests -p 'test_watch_head_canal_counterpoint.py'
lake build Rule30.WatchHeadCanalCounterpointResult
```

The packed runner evolves ordinary rows and checks every tick up to
the break or the certified lock. The separate diagnostic loop checks
the lower boundary and the full intervening periodic prefix.
[Result](../../../Rule30/WatchHeadCanalCounterpointResult.lean) collects the
ordinary verdict, common station and diagnostic theorems.
[Source](../../../Rule30/WatchHeadCanalCounterpointSource.lean) proves the exact
command cases. [Tape](../../../Rule30/WatchHeadCanalCounterpointTape.lean)
checks the physical contacts. [Race](../../../Rule30/WatchHeadCanalCounterpointRace.lean)
handles the two common probes and the tick-46 edit. [Window](../../../Rule30/WatchHeadCanalCounterpointWindow.lean)
proves the unrestricted tail result. All endpoint certificates use
kernel reduction and mathematical propagation and lock proofs.
