# Single-cell program signals on a moving Rule 30 queue

At every recognized launch of a three-entry cyclic tag program,
six individual moving cells provide the following signals.

| Moving site | One exactly when |
| ---: | --- |
| 2 | Tape empty |
| 15 | Head zero |
| 142 | Head one |
| 69 | Phase 0 and head one |
| 85 | Phase 1 and head one |
| 119 | Phase 2 and head one |

The same information fits in **three adjacent cells**, at sites
70 through 72. Site r means physical site t+r after t ticks.
A single patch of the input word on a zero left tail and fixed
period-143 right tail works for all three-entry programs. The
program enters through the observer's three fixed count tables.

[Ring.pilot](../../../Rule30/CompassRingRun.lean) applies to the
[proof plan's pilot](../../../Rule30/Plan/Pass.lean), whose appendants
are 10, 01, and the empty string. Reading a one in phase 2 is
the marked event. For every input w the theorem gives

```
Halts next Plan.pilot.marked (initial Plan.pilot.prog w)
  ↔ ∃ m t, Runs (compile Plan.pilot) (code.row w) m t ∧
            run (code.row w) (32*t) (119+↑(32*t:Nat))=true.
```

**The launch condition is essential.** The single cell reports
correctly at launches. On an always-on reading it lights within
384 ticks on every input, even the empty input. The observer
also follows moving coordinates, uses variable-width clearances
and compares a strip with a previous row. This leaves the
fixed-site detector and autonomous scheduling problems open.

## Encoding

The [carrier](../../../Rule30/WatchHeadPilotClock.lean) has an upper
clock of period 13 under 32-tick strobes. Below the origin the
same rows implement the first-clearance bands of
[Queue](../../compass_queue/overview/README.md). At launch j the carrier index is
E(j,w) = 16^j (B(w)+1), where the empty tape has B = 12.
For a symbol b followed by tail w,

```
B(b :: w) = digit(b, head(w)) + 16 B(w).
```

| b | No successor | Next zero | Next one |
| ---: | ---: | ---: | ---: |
| 0 | 10 | 12 | 6 |
| 1 | 12 | 14 | 8 |

Modulo 13 the term depending on the successor cancels its
contribution from the rest of the tape. B has residue 12 when
empty, 7 for a zero head, and 9 for a one head. Multiplication
by 16 has order three. This gives the following measured table.

| Phase | Head | E mod 13 | Raw sites 70–72 |
| ---: | --- | ---: | --- |
| Any | Empty | 0 | 000 |
| 0 | 0 | 8 | 101 |
| 0 | 1 | 10 | 010 |
| 1 | 0 | 11 | 011 |
| 1 | 1 | 4 | 100 |
| 2 | 0 | 7 | 111 |
| 2 | 1 | 12 | 110 |

[Signal](../../../Rule30/CompassRingSignal.lean) proves the six literal
lines. [Triple](../../../Rule30/CompassRingTriple.lean) proves the adjacent
decoder. No rank or address is needed to read these cells.

## First returns

Sites 69, 85 and 119 select the corresponding count table. No
active line means no append. A pop locates tap 4j by the first
one below −2. It waits for the first positive strobe at which
the band above tap 4(j+1) clears. This is the next multiple of
16^(j+1). At that exact row, the remaining tape is already in
launch form, with its updated phase and head visible.

An empty output returns immediately at that point. For a nonempty
appendant v there are two cases.

* On a newly empty tape, take B(v)−12 clearances at the new
  address.
* Otherwise, call the surviving launch y. Search by popping until
  the empty line lights. The last nonempty launch gives the last
  bit b at address k. From there the pop reached stream index
  208·16^k. Take B(b :: v)−208 additional clearances at tap 4k.
  Then wait for the first positive match of the corresponding
  band of y.

The last surviving digit changes its successor code when needed.
Every digit below that one stays in place. [Suffix](../../../Rule30/CompassRingSuffix.lean)
proves that the old stream index is 16^k B([b]) + d, with
0 < d ≤ 16^k. The new index must be 16^k B(b :: v) + d.
The comparison restores exactly d strobes. The rest of the tape
is arbitrary. [Extend](../../../Rule30/CompassRingExtend.lean) proves the
whole resulting row, and [State](../../../Rule30/CompassRingState.lean)
shows that every subsequent command sees the literal next CTS
configuration.

[Trial](../../../Rule30/CompassRingTrial.lean) implements the launch test
as a bounded Boolean calculation at a proposed strobe. A step
count and return schedule are not required inputs.
[Growth](../../../Rule30/CompassRingGrowth.lean) proves a separate example
with unbounded length, appending 11 on every one.

## Scope of the obstruction

The complete launch rows of every input are phases of a single
moving orbit. The empty input's moving trajectory contains the
entire future of input 001. Input 001 marks and the empty input
does not. [Boundary](../../../Rule30/CompassRingBoundary.lean) therefore
rules out **any** predicate of the current moving row alone
checked at every tick for this encoding and pilot. The conclusion
does not cover absolute-site detectors.

## Replay

```sh
lake build Rule30.CompassRingTrial
python3 -m unittest discover -s tests -p 'test_compass_ring.py'
python3 -m research compass_ring --word 001 --steps 4
python3 -m research compass_ring --word 1 --steps 1 --full
python3 -m research compass_ring --rules '0,,' --word 10 --steps 3 --full
```

All three examples were replayed with AVX-512. For the pilot
on 001 the raw mark is at physical site 4823 at tick 4704.

| Tick | Head | Raw sites 70–72 | Active program line |
| ---: | --- | --- | --- |
| 0 | 0 | 101 | None |
| 96 | 0 | 011 | None |
| 4,704 | 1 | 110 | 119 |
| 29,280 | Empty | 000 | None |

On input 1 the pilot appends 10 and returns at tick 1,655,904.
The third example retains the old zero, adds a zero and returns
at tick 1,557,536.

The replay uses exact finite cones in chunks. At each boundary
it keeps the full measured strip and one period of the right
continuation. In the moving frame all dependencies point right.
The default also computes the initial strip directly and verifies
it independently. The `--full` switch first materializes the entire
finite input patch. Neither mode edits the trajectory.
