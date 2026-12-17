# A stationary parity register chooses which generated heads report

Watch **00001 at sites 1 through 5 on every tick**. On every finite
binary tape, this detector reports once per marked command of the
cyclic tag system below. It stays silent on the empty tape and on
unmarked runs. It works through repeated reports, including after
arbitrarily many failed tests. The register remains at sites 7 and 9.

| Source phase | Appendant on a one | Marked on a one |
| --- | --- | --- |
| 0 | 00 | No |
| 1 | 1000 | No |
| 2 | Empty | Yes |
| 3 | Empty | No |

Phase zero starts the computation. Each nonempty step removes the
head. A zero appends nothing. The empty tape stays empty.

The Lean entry point is [QuickIslandsRange](../../../Rule30/QuickIslandsRange.lean).
In `Rule30.Quick.Islands.Tag`, both `Layout.compact` and `Layout.apart`
give a fixed encoding and a full-row simulation. The two encodings
use the same detector, left period of 2,145 cells, blank right tail and
state transitions. The compact patch grows linearly with tape length.
The separated patch grows geometrically and gives each input bit its
own disjoint region. Both run by ordinary Rule 30 after installation.

You can also [read a single column](../islands_signal/README.md).
Site 1 announces a test with 11100 and gives its answer one tick
later. Site 2 reads 10100 exactly at a hit. Both work without a clock.

## What a generated report depends on

Let n be the input length. If a one at original position i in phase 1
writes `1000`, the one it writes has address n plus the number of
symbols written before that command. Thus all earlier phase-zero
ones contribute two positions each. Each such contribution reverses
whether the generated one is marked, for even n. Phase-one writes
add four each, preserving this choice.

For odd n all generated ones have odd addresses, since every appendant
has even length. For even n all generated ones have even addresses
and therefore cannot write another one. These observations classify
every possible generation. [Written](../../../Rule30/QuickIslandsWritten.lean)
proves the classification against the actual tapes of `CTS.next`.

For instance, the tapes `(10001100)ⁿ1100` exercise n enabled tests
that fail before a single successful test. Each failed test follows
two writes of `00` and corresponds to a real write of `1000`. The
compact detector reports exactly once, at tick `3840n+1757`.
On `01000` the source keeps generating a new `1000` every four steps
and the detector stays silent forever.

## A one-cell change reverses every later test

In the compact layout a slot lasts 240 ticks. It starts with the
same bit at sites 7 and 9. Use an independent copy for either
diagnostic.

* Flip site 7 at the start of any slot. All enabled tests from that
  slot onward now have the opposite answer. Site 9 was left untouched.
* In a write slot, flip site 7 at offset 60, immediately after the
  operation has put its result there. The remainder of the slot is
  silent. Every subsequent enabled test reverses.

In both cases the instruction stream stays unchanged, including
future writes. Other ticks remain silent. These statements also
hold for a separated installation at its physical slot indices.
[Persistence](../../../Rule30/QuickIslandsPersistence.lean) proves both
effects for arbitrary streams. No edit occurs on the ordinary run.

On `11001100` the first and second phase-one writes create ones at
source addresses 10 and 16. The former is marked. In the compact
layout the ordinary alarm fires only at 2,717. Changing just the
new result at tick 2,460 silences that report and enables the
second test at 3,677.

```sh
python3 -m research quick_islands 11001100 --flip 10 --written --check
python3 -m research quick_islands 110001000100 --flip 14 --written
python3 -m research quick_islands --all 7
```

The replay checks a whole Rule 30 light cone through the finite
instruction list and an extra idle interval. It compares against
an independent FIFO source run through the original input and
the first generation. The theorems cover all subsequent ticks.
The optional `--check` regenerates the 16-bit prefix and route
tables for both ordinary and edited transitions.

## The installation

There are `3n+3` logical slots. The loader reads the tape by index
and uses only its length and the indicated single input bit per slot.
Every other slot in the layout below is idle.

| Logical slot | Operation |
| --- | --- |
| 0 | Set the initially zero register to one by toggling it |
| 1+i | For phase 2, enable a test if input i is one |
| n+1 | Toggle unless n has residue 2 modulo 4 |
| n+2+i | For phase 0, toggle on a one. For phase 1, a one enables a test if n is even and toggles the register if n is odd |
| 2n+2+i | For phase 3, toggle on a one to retain that input in the physical program |
| 3n+2 | Fixed final toggle identifying the end of the finite program |

The index i ranges from zero through n−1. Each raw input controls one
slot. No count of earlier ones or source answer is supplied. In
particular, one fixed tape length suffices to prepare all the
locations before any input is known.

For compact installation physical slot j is logical slot j. The
western part is solved by inverse Rule 30 using the chosen sequence
of commands. The initial patch starts at `1−W` and has `W+10`
cells where `W=16+4290(3n+3)`. One command change may affect many
physical cells in that patch.

For separated installation logical slot i uses physical slot s(i),
with `s(0)=0`, `s(1)=25` and `s(i+1)=20s(i)+97` for i≥1.
Apply the same margin formula with `s(3n+2)+1` physical slots.
For an input assigned to slot i the following hold.

* Site `−240s(i)−11` initially contains the literal input bit.
  Its complement is present at site 0 exactly `240s(i)+11` ticks later.
* For sites −k with `240s(i) ≤ k < 16+4290(s(i)+1)`, the entire
  patch depends on just that input bit at the given length.
* Changing the input bit leaves all other sites exactly unchanged.
  The width bound and following gap make these regions disjoint.

This permits installing each patch from its own pair of choices
independently. [Apart](../../../Rule30/QuickIslandsApart.lean) proves the
separation by reconstructing the row westward from agreement after
an operation and a sufficiently long untouched interval.
[Single](../../../Rule30/QuickIslandsSingle.lean) specializes it to the input
bits. The Python helper `spread` expands the physical slots literally.
Only short separated prefixes are practical to replay.

## Operation and proof boundary

The controller uses the [mixer](../mixer/README.md) representation. The
first 60 ticks either preserve the register or invert it silently.
A test starts by inverting the register. It then runs the 54-tick
emit instruction, so the watched word indicates a one in the
original register exactly at offset 77. A 66-tick command restores
the time alignment, followed by 60 silent ticks. The complete test
preserves the register. The proofs allow both values of the next
higher bit at every tick of the new commands.

[Scan](../../../Rule30/QuickIslandsScan.lean) links the pre-test values of
sites 7 and 9 to the actual cumulative write lengths.
[Time](../../../Rule30/QuickIslandsTime.lean) constructs a strictly increasing
comparison clock for every source command. It uses write lengths in
the proof. The detector gets no clock. `Layout.exact` identifies
all reports at precisely the marked command rows. The proofs of
[encoding](../../../Rule30/QuickIslandsCode.lean) and
[simulation](../../../Rule30/QuickIslandsSimulation.lean) also show that the
whole physical row uniquely determines its source configuration at
these comparison times.

The controller specializes to the four rules above. Its operations
come from the original tape and length. Generated head positions are
decided using the repeatedly updated physical parity bit. The
construction does not give a general return route from arbitrary
moving Queue taps or a universal cyclic tag simulator.
