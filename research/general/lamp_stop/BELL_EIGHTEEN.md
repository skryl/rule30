# A live bit switches a stationary 18-tick alarm

Five adjacent inputs drive a Rule 30 gate. Its output can travel
arbitrarily far before reaching a stationary receiver. A true output
starts an infinite train of local alarms. A false output leaves that
detector silent forever.

The detector looks for `1110110` at sites −24 through −18 and a high
at site −8, all in the same row. It has no clock, counter or knowledge
of the input. Only these eight sites are inspected.

## Running the experiment

From the repository root, try the following commands.

```sh
python -m research.general.lamp_stop.borrow_bell_eighteen 00000 --n 2
python -m research.general.lamp_stop.borrow_bell_eighteen 10000 --n 2
python -m research.general.lamp_stop.borrow_bell_eighteen 00000 --n 2 --change 41
```

With this distance the live result reaches site 7 at tick 86. In
the first run, the alarm fires at 107, 125, 143 and every 18 ticks
thereafter. The second run has no alarm. The third run is a causal
test. It flips one cell of the first run at tick 41 and prevents
every alarm.

## What the input controls

Choose any natural number n and set `a = 13 + 36n`. Put the following
nine cells at sites a through a + 8, in order from west to east.

```text
1 0 B G H D L 1 0
```

Only the five letters can vary at this distance. The gate computes

```text
if G or H then not B
else if L then B
else (not D) and (not B)
```

For example, setting B, G and H to zero gives NOR of D and L.
At tick 8 the complement of the result is an actual cell at a.
From then until tick T = 14 + 36n, the causal path lies at site
7 + T − t on tick t. Flipping any single cell on this path reverses
the entire later alarm behavior. At T the gate result reaches site 7.
At T + 21 the register has settled and the first report is possible.

The [five-input theorem](../../../Rule30/LampStopBorrowBellEighteenSignal.lean)
checks every n and all five inputs. The [flight proof](../../../Rule30/LampStopBorrowBellEighteenFlight.lean)
rules out accidental earlier hits. The [intervention theorem](../../../Rule30/LampStopBorrowBellEighteenFlip.lean)
also checks odd ticks between the two-tick moving samples.

## How the receiver stores the bit

The [input port](../../../Rule30/LampStopBorrowBellEighteenPort.lean)
accepts any cell at site 7. Everything farther east is free. A 13-tick
header and an 8-tick lane turn this bit into a recurrent 18-cell word.
The low bit of each hexadecimal word is the westernmost site.

| Stored bit | Initial sites −8…7 | Sites −7…4 at +13 | Sites −17…0 at +21 |
| --- | --- | --- | --- |
| 0 | `0901` | `d10` | `0a46a` |
| 1 | `8901` | `4c8` | `2aa6a` |

Every 18 ticks the 18-cell word **and the entire half-line to its
west** recur. Both words use exactly the same western preparation.
The eastern continuation may be arbitrary at every such return.
The actual stored bit sits at −8 at these times. A seven-cell mark
to its west identifies the correct phase and excludes every other
phase. See [boundary checks](../../../Rule30/LampStopBorrowBellEighteenCheck.lean),
[recurrence](../../../Rule30/LampStopBorrowBellEighteenLoop.lean)
and [sensing](../../../Rule30/LampStopBorrowBellEighteenRead.lean).
A [second inlet](../../../Rule30/LampStopBorrowBellEighteenPin.lean)
accepts a single bit at −9 on a different preparation, with latency 17.

## Why a finite installation suffices

Each site on the stationary western half-line has two 18-bit temporal
masks, the cell itself and its OR with its eastern neighbor. At −18
they are `3ae5e` and `3af7e`. The [column law](../../../Rule30/LampStopBorrowBellEighteenTrace.lean)
recovers the next pair westward. From −29 onward, moving 930 sites
west advances the phase by two ticks. Nine such shifts give the
[spatial period 8,370](../../../Rule30/LampStopBorrowBellEighteenField.lean).

A local `010` in a row fixes an inverse boundary three sites farther
west. Such a triple occurs in every phase within the next 29 sites
of the repeated block. The [uniformity proof](../../../Rule30/LampStopBorrowBellEighteenUniform.lean)
therefore recovers the same western stock even after an arbitrarily
long approach. Taking flight lengths in steps of 36 keeps the phase
unchanged. The eastern background in the example is all zeros.

The [installer and replay](borrow_bell_eighteen.py) take the first
available synchronizing triple at each inverse step, reducing the
size of the finite patch. Once installed, only the ordinary Rule 30
update runs. The replay length never enters the installation.

## A signed source

The [signed-register version](BELL_EIGHTEEN_SIGNED.md) replaces the
five literal gate by an unbounded finite tape of arithmetic operations.
It also tests a selected snapshot of the eight-phase construction.

## What remains open

The distance n still determines a finite preparation on the west
and the date of the first opportunity to ring. The five inputs
determine whether ringing ever starts. The recurrent register is
protected from later eastern changes once it has settled. This
receiver alone cannot listen for a second, unscheduled event after
that point. A universal construction still needs a source whose
own unbounded computation chooses when to deliver a halt.
