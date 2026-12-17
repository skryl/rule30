# Two distant writes can redirect one fixed alarm

A Rule 30 row writes two bits into initially blank sites. The bits
return at a sequence of increasing physical addresses. Pick any
crossing number N. One installation places crossing N at the origin
with the same 40-site detector as every other installation. That
detector fires exactly once on input 11 and never on 00, 01 or 10.

Choose any earlier crossing and start a separate copy of the 11 run
there. Change only the two stored bits to b and c. Every subsequent
crossing computes their NAND and their AND. The alarm at the designated
tick now fires exactly for b = c = 1. Either single change suffices
to suppress that signal. Ordinary runs have no edits.

## Reproduce the checks

Run from the repository root with Python 3.10 or later.

```sh
python3 -m research.bobbin.station.flight
python3 -m research.bobbin.station.bobbin_station --source
python3 -m unittest tests.python.bobbin.test_bobbin_station
lake build Rule30.BobbinStationResult
```

[flight.py](flight.py) runs all four inputs and all four storage
replacements through the finite crossing. It checks the edge on
approach and the detector at every local tick through 29,402.
[The Lean proof](../../../Rule30/BobbinStationResult.lean) handles
the exponential gaps between crossings and the whole infinite future.
The Python run does not simulate those gaps.

## Where the stored bits go

Let P = 2^m with m ≥ 6352 and D = NP. Crossing k has displacement
kP − D. Add this displacement to every site and kP to every tick in
the following table, for any k ≥ 0.

| Local tick | Local sites | Rule 30 values |
| ---: | --- | --- |
| 0 | 7, 8 | p, q |
| 8 | 1 | p |
| 552 | 1 | q |
| 1,088 | 1,081 and 537 | p, q |
| 1,088 | 6 | 0 on all inputs |
| 5,992 | 1 | p NAND q |
| 6,256 | 6 | p AND q |

The fixed alarm watches sites −33 through 6 on **every** tick for
`0x80754ee31b`, with site −33 in the low bit. Its only possible time
is D + 6,256. The translated copies in the table describe actual cells.
There is no moving reader in the alarm.

The [initial row](../../../Rule30/BobbinStationReceiver.lean) has a
zero eastern background and an alternating western background. A
finite inverse of Rule 30 puts the required station at the origin
at tick D. The inverse acts on the initial station word. It uses
no gate answers. The [cone theorem](../../../Rule30/BobbinStationCycle.lean)
shows that through the decision tick all variable cells in reach
of the watch are the two literal inputs at 7 − D and 8 − D.
Other input-dependent cells of the inverse lie too far west to
affect those observations.

[Periodicity of the leading block](../../../Rule30/BobbinStationFlight.lean)
gives the recurrence. [Transport](../../../Rule30/BobbinStationTransport.lean)
applies the same identity to the row immediately after a diagnostic
change. The distance theorem places as many earlier storage events
as requested beyond any chosen distance west of the alarm. Each
event is tested separately. These are repeated uses of **two bits**.
The ordinary proof excludes all stray alarms. For early diagnostic
changes the theorem concerns the designated tick and the specified
later copies.

## A second installation with four delayed transfers

[bobbin_station.py](bobbin_station.py) starts with a single prepared
western program from the [four-link experiment](../../quad/command_relay/README.md).
It evolves the packed row by Rule 30 throughout. After the last answer
it allows any requested number n of extra keep instructions, then one
erase and a continuing NAND loop. The same detector fires exactly
at 78,336 + 272n on 11 and is silent forever otherwise.

| Write tick | Site | Reload at site 7 | Next answer at site 1 |
| ---: | ---: | ---: | ---: |
| 7,616 | 1,625 | 15,776 | 20,136 |
| 22,304 | 2,169 | 33,728 | 37,816 |
| 40,256 | 2,441 | 51,408 | 57,400 |
| 60,384 | 2,985 | 75,072 | 78,072 |

In a copy of 11, clearing just site 1,625 at tick 7,616 reverses all
four later recovered operands and [suppresses every alarm](../../../Rule30/BobbinStationEdit.lean).
A [different check](../../../Rule30/BobbinStationStored.lean) replaces
just the first two records at tick 1,088. Their AND still decides
the eventual signal. Some intermediate answers differ from the
ordinary runs with the same input labels.

## What the five rules establish

The independent FIFO replays use the
[exact compiler](../../forward_loom_bobbin/exact/README.md) for
`10000, 00100, 01000, 0, 00110`. On each crossing four samples
match four ordered high commands for a two-NAND source. The longer
installation matches [eight ordered high commands](../../../Rule30/BobbinStationSource.lean)
for a six-NAND source. A zero sample corresponds to phase 1 appending
`00100` and a one to phase 3 appending `0`. Only 11 exhausts either
source queue. Both physical alarms agree with that predicate.

These are projections of selected FIFO commands. No external queue
drives the row. Neither construction simulates all intervening
commands or supplies a universal source. The count of earlier visits
is chosen at setup. Addresses grow indefinitely on one orbit, while
the two logical operands in this study recur unchanged.
