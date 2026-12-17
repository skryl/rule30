# The true cyclic tag head on every return

Read **site 1184 at tick 69,537 k + 66,987**. It gives the actual
head of the source queue at deletion k, with zero after exhaustion.
This applies to the three input decisions, the arbitrarily long
intervening data and every generated digit through the installed
horizon. A high issues the current whole appendant.

Use the cyclic table **11, 01, 001, ε, ε, 001**. The input is
`abc` followed by any number of `de0000` blocks. Both d and e
can vary freely per block. Let L denote the original length.
Each free old digit falls under ε, so the entire generated queue
waits unchanged behind those blocks.

| abc | Generated tape at turn L | Further deletions until empty |
| --- | --- | ---: |
| 000 | ε | 0 |
| 001 | 001 | never |
| 010 | 01 | 2 |
| 011 | 01001 | 7 |
| 100 | 11 | 2 |
| 101 | 11001 | 7 |
| 110 | 1101 | 13 |
| 111 | 1101001 | never |

## Physical storage and the common readout

The first three turns use [Toggle](../../hidden_tile/holly_toggle/README.md) to
rotate the three bits. Each bit becomes a physical write at 1184 before
returning to the original register. From turn 3 through L inclusive,
sites 4, 6 and 7 at the beginning of each turn hold ¬a, b and c.
These three independent decisions represent eight distinct generated
queues of up to seven digits. The seven digits are compressed into the
three-bit register.

Each subsequent old digit has one dedicated instruction. It appears
on the same physical pin, with all eight previous register values
preserved. [The paths](../../../Rule30/TagRelayHeadOld.lean) use 585 routing
commands, ten spins, a pair of commands, six spins and 189 return
commands. Every spin is 327684. The old head enters through these
fixed instructions. It is supplied at initialization.

| Old bit | Command at the contact | Next command | Return |
| --- | ---: | ---: | --- |
| 0 | 357870 | 328479 | Identity on all eight inputs |
| 1 | 2502 | 20840 | Identity on all eight inputs |

The first eight turns following L use a
[phase-specific codebook](../../../Rule30/TagRelayHeadBook.lean). The actual
head remains in complemented site 4 at the return. All later generated
turns use the canonical Holly queue format. Each generated read uses
the very same lead and crossing, with changes confined to the last
189 commands. [Twelve post-maps](../../../Rule30/TagRelayHeadKeys.lean)
implement the eight transient and four recurring updates. The physical
controller ignores the orbit certificate used in the correctness proof.

## Removing one appendant changes future heads

These comparisons use the same initial row as the ordinary run.
Force a single bit at site 1184 and let Rule 30 resume without
further intervention.

* On input 111, suppressing the first or second write gives a first
  empty turn at L + 7. Suppressing the third gives L + 13.
  The [substitution theorem](../../../Rule30/TagRelayHeadFeedback.lean)
  also handles any one of the three initial decisions on any input.
  Every subsequent pin reads the head for the revised triple.
* On either live branch, turn k = L + 8 + 3j begins with queue 1.
  That one issues **001**. Its two zeros and then its one control
  the next three physical returns. Suppress the one at turn k and
  the queue is empty at k + 1. The proof covers any j for which
  the turn is installed.

On those comparisons from 111, the entire sensor column at −850
differs only at ticks 69,537 m + 1,291 for empty returns m through
the last return. This includes every window crossing the intervention.

## Fixed backgrounds and alarms

[Head.experiment](../../../Rule30/TagRelayHeadAlarm.lean) uses the same western
period of 101 and a blank east for all inputs and durations.
Choose n = L + 13 + r returns with arbitrary r ≥ 0. At most
10,817 + 709,278n initial cells lie between the periods. For fixed old
data and n, only sites 0 through 10 vary with abc.

Either fixed [terminal test](../stock/README.md) detects halting
exactly. A 69,842-bit spatial word starts at −70,324, or a
69,475-tick word starts at −850. The only possible starting tick is
69,537 n + 965. The shorter Holly mark can also occur while the old
data are still present on input 000. The terminal tests reject those
starts. All-time statements are proved in Lean even though the
installation contains only n deletion instructions.

The [source](../../../Rule30/TagRelayHeadSource.lean) and
[controller](../../../Rule30/TagRelayHeadControl.lean) scale independently
with old length and post-release duration. The controller still has
only three bits of generated storage. Each original free digit arrives
through its own preinstalled instruction. This family does not give
an unbounded queue.

## Replay

```sh
make preload_fast orbit_fast
lake build Rule30.TagRelayHeadFeedback
python3 -m research tag_relay_head 111 11 --flip 17
TAG_HEAD_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_head.py -v
```

Here `11` supplies one block `110000`, L = 9, and turn 17 is a
generated one. The first short mark is at 1,252,631. The terminal
alarm starts at 1,530,779. The [replay](tag_relay_head.py) samples
the edited tick immediately before setting the bit. It builds the
observed light cone by default. Pass `--full` to materialize both
outer seams. The [tests](../../../tests/python/tag_relay/test_tag_relay_head.py) check all
16 old contacts, 192 active register and edit combinations, and
optionally two full 22-return sensor traces.
