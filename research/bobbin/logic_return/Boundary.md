# A ten-low boundary port

**Status.** The five-rule FIFO with one additional rear operation supports
an arbitrary number of successive divisions by five. A finite test reports
the first input to the divider with nonzero remainder. The test uses one
head command and current finite control. The rear operation and its live
wires remain open in ordinary Rule 30. This is a conditional interface
for the universality search.

## What changes at the source

As usual, the five phases rotate after each command. A high command emits
the ordinary phase-dependent offspring. The additional operation applies
only to the tenth successive low after a high. At that command the machine
emits a short run of lows and advances a second, nine-position control.
Longer low runs give no further emissions until the next high.

The low counter starts saturated at ten. The control starts at index zero.
The repeated packet of the input has one high in each five-bit slot,
with offsets `1 1 2 3 2 2`. Load N copies followed by fourteen lows.

| Control index | High labels in one group | Offspring bits | Cursor entering offspring | Lows added | Next cursor |
|---:|---:|---:|---:|---:|---:|
| 0 | 30 | 130 | 4 | 10 | 4 |
| 1 | 25 | 105 | 4 | 12 | 1 |
| 2 | 25 | 125 | 1 | 10 | 1 |
| 3 | 30 | 90 | 1 | 14 | 0 |
| 4 | 20 | 80 | 0 | 10 | 0 |
| 5 | 20 | 80 | 0 | 11 | 1 |
| 6 | 19 | 75 | 1 | 10 | 1 |
| 7 | 15 | 55 | 1 | 11 | 2 |
| 8 | 11 | 35 | 2 | 12 | 4 |

One group initially contains five packets. Each ordinary group preserves
the cursor, so concatenating any number of groups repeats the offspring
word without changing its alignment. The largest interior zero run in
these repeated words is eight, counting runs across joins. The appended
lows are enough for exactly one insertion event per generation. Every
old command after the event is low, so its insertion lands at the end of
the offspring. The tick rule itself has no access to generation length.

After nine generations each group has become one packet of six high
labels with cursor four. The initial raw slot layout need not be
recreated. The high labels and the delimiter suffice for the next pass.

For the **unmodified** five-rule source on 5m packets, the first two
offspring generations have the right high labels. Their write cursor
after the second generation is four, where the divider requires one.
Consequently the first high of the third generation has label one,
where the divider requires three. The raw third offspring words still
agree before padding. The incorrect alignment changes their descendants.

## A single command can report the first remainder

With N = 5^k m and m positive and coprime to five, the first report occurs
after 9k+2 generations plus two individual commands. Use this predicate
on every command.

```text
head is high AND zero counter is saturated AND control index = 2
             AND current source phase is different from 1
```

The phase on that command is (1+m) mod 5. The proof excludes every earlier
command. The device needs no outside count of generations or packets.
For example, the augmented queue on 625 packets first reports at command
140102, phase two, after 38 insertions. The predicate is local to the
extended FIFO. A fixed-site Rule 30 alarm still needs a physical connection.

## Interface to the two-bit meter

Each legal signed meter command translates the count and permutes the
two auxiliary bits. Any fixed sequence of such keys is injective on
its legal inputs. A direct representation of age with one distinct
complete meter state per age cannot implement the high-command reset
with a fixed key sequence.

Instead carry the number of highs among the ten preceding commands.
With current bit b and the outgoing ten-command-old bit a, install a
key that updates the count by b−a. Only three records are needed.
Subtraction is legal because a departing high is included in the count.

* Before the key, the raw zero probe reports that the counter is saturated.
* After the key, the departing bit AND the new raw zero probe reports
  exactly the first tenth consecutive low.

The probe is a single Rule 30 cell at relative tick 15 and ray n+10.
Successive key cuts are separated by 1,212 ticks and 1,854 rays. The
conditional port theorem derives both probe values and the first report
from the initial meter state and the wire contract. Its hypotheses still
require a delayed copy of the command, the two bits selecting the proper
meter stock at each cut, the rear insertion gate, and a control update.
A finite prewritten stock for a known input word tests the physical meter
alone. It does not supply those live wires.

## Reproduction

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary 625
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary 1 --meter
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_boundary.py
```

The second command runs an ordinary Rule 30 orbit with meter records for
the 44 known input bits. The delayed-bit gate fires at offset 37.
The longer queue replay compares a saturating latch against rolling
Hamming weight. Neither execution preloads the number of divisions.

| Lean module | Main statements |
|---|---|
| [Boundary](../../../Rule30/BobbinLogicTailBoundary.lean) | Single-head tick, bounded control, exact one-shot release |
| [Clock](../../../Rule30/BobbinLogicTailBoundaryClock.lean) | `population` for all positive populations and all division depths |
| [Read](../../../Rule30/BobbinLogicTailBoundaryRead.lean) | `valuation` and silence at every earlier tick |
| [Gap](../../../Rule30/BobbinLogicTailBoundaryGap.lean) | `needed` for each residue correction and `difference` for ordinary Bobbin |
| [Meter](../../../Rule30/BobbinLogicTailBoundaryMeter.lean) | `lock` for legal key sequences, `contact` for the rolling window |
| [Port](../../../Rule30/BobbinLogicTailBoundaryPort.lean) | `Supply.raw` and `first` under the explicit connection contract |

## The four-state port removes the delayed bit

The smaller connection uses just the current head bit and whether the
phase is four to select a Rule 30 table. Each table has the same duration
of 1,002 ticks and width of 1,503 rays. The zero flag is a single cell at
relative tick 15. Table selection has no dependence on that flag or the
nine-stage index.

Divide the raw stream into groups of five commands ending at phase four.
Two complete groups of lows suffice to recognize a delimiter. The four
states in order are armed, clean prefix after a dirty group, clean prefix
after a clean group, and dirty current group.

| Head | Phase | Outputs for old states 0, 1, 2, 3 |
|---|---|---|
| Low | 0 to 3 | 0, 1, 2, 3 |
| Low | 4 | 0, 2, 0, 1 |
| High | 0 to 3 | 3, 3, 3, 3 |
| High | 4 | 1, 1, 1, 1 |

The port starts armed at stage eight. Its initial queue contains N
ordinary input packets followed by two lows. When a high arrives while
armed, the rear emits the pending low run immediately before that high's
ordinary offspring and advances the stage. The pending length is the
corresponding table entry in the first section plus five. These five
extra lows preserve all subsequent source phases and guarantee at least
two complete low groups at any alignment. The shortest pending insertion
is fifteen lows.

At a report, the old stage is one, the raw zero flag and the current
command are both high, and the source phase differs from one. For one
packet, this happens at command 92. The three high commands with an
active zero flag are 1, 51 and 92. This shows why the zero flag by
itself is insufficient.

The finite replay below translates the augmented queue's computed head
stream into physical records. On the resulting single Rule 30 orbit the
probe at command j is read at tick 15+1002j, site −11−501j. The physical
initialization still uses a supplied stream, and the stage, command and
phase still gate that raw reading externally. An autonomous implementation
needs to supply the current head command to a physical record and direct
the raw flag to a returning rear writer on the same orbit.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_four 1 --orbit
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_boundary_four.py
```

| Lean module | Main statement |
|---|---|
| [Four](../../../Rule30/BobbinLogicTailBoundaryFour.lean) | The four tables never mistake an interior low run for a marker |
| [FourCut](../../../Rule30/BobbinLogicTailBoundaryFourCut.lean) | The pending insertion restores the layout for another generation |
| [FourSignal](../../../Rule30/BobbinLogicTailBoundaryFourSignal.lean) | `firstHit` proves the first report and residue for every positive count |
| [FourWire](../../../Rule30/BobbinLogicTailBoundaryFourWire.lean) | `wire` derives the report from raw cells under a stock and rear connection |
| [FourReplay](../../../Rule30/BobbinLogicTailBoundaryFourReplay.lean) | `observed` and `replay` verify a finite, execution-dependent board with blank exteriors |

## A one-cell input and a one-cell request

The four-state register also accepts a raw binary command at one
fixed offset per slot. The input is cell *n* on a right ray *n = t−x*.
At a live command boundary all later cells can stay exactly the same
when that one bit changes. The two 18-bit headers are 0x5624 and
0x5625 in low-bit-first order. They occupy the same space and take
the same time. A low input applies a reversible two-bit update and a
high resets the pair. Five more gates selected solely by command phase
restore the correct mode for the next slot.

The request is active low at tick 7, ray *n+6*. It combines the
incoming bit with the armed state inside Rule 30. The gate is high
for all other combinations. The whole slot lasts 523 ticks across
783 rays, ending with exactly the supplied continuation in both cases.

For N = 5ᵏm with m congruent to 3 or 4 modulo 5, the first request
at command phase 4 or 0 reveals which residue occurred. All earlier
requests occur at phases 1, 2 or 3. Counting commands from zero, the
finite replay samples the gate at tick 69+523j, site −45−260j. With
N=3 the requests occur at 1, 111 and 204. Only the last qualifies,
at tick 106761 and site −53085.

This is a moving probe on a finite, precompiled command stream. The
initializer still derives the stream from the augmented FIFO. Changing
one bit at a live cut is a diagnostic intervention, distinct from
changing just one initial cell. An autonomous version must generate
each head bit and let the physical request steer the rear writer. The
periodic sampling rule also leaves the stationary alarm open.

| Lean module | Main statement |
|---|---|
| [Pin](../../../Rule30/BobbinLogicTailBoundaryPin.lean) | The two headers implement a permutation and reset with a common suffix |
| [PinBit](../../../Rule30/BobbinLogicTailBoundaryPinBit.lean) | `step` proves the raw gate and exact slot update |
| [PinWire](../../../Rule30/BobbinLogicTailBoundaryPinWire.lean) | `Supply` states the needed input and rear connection |
| [PinPhase](../../../Rule30/BobbinLogicTailBoundaryPinPhase.lean) | `ordinaryBefore` excludes both exceptional phases before the report |
| [PinProbe](../../../Rule30/BobbinLogicTailBoundaryPinProbe.lean) | `firstSample` proves the first qualifying request under that connection |
| [PinReplay](../../../Rule30/BobbinLogicTailBoundaryPinReplay.lean) | `replay` proves the finite board statement with blank exteriors |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pin 3
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_boundary_pin.py
```

## An alternative using signed weights

A second port avoids delayed bits by maintaining a balance. Each packet
has zero net weight. The low tail brings the balance to zero for the
first time on its very last command. For the variable 26-bit packet the
weights are particularly simple. Five highs each add two. Ten odd-position
lows each subtract one. Even-position lows hold. Starting at five, the
count stays positive for any number of packets, then reaches zero after
the ten tail lows. The two physical meter keys per command toggle pair
parity internally. The other stages use fixed signed tables.

[Balance](../../../Rule30/BobbinLogicTailBoundaryBalance.lean),
[Run](../../../Rule30/BobbinLogicTailBoundaryBalanceRun.lean), and
[Signal](../../../Rule30/BobbinLogicTailBoundaryBalanceSignal.lean)
verify the complete augmented source up to its first depletion with the
wrong phase. [Bound](../../../Rule30/BobbinLogicTailBoundaryBalanceBound.lean)
limits every post-update balance to 0 through 7.
[Keys](../../../Rule30/BobbinLogicTailBoundaryBalanceKeys.lean),
[Refill](../../../Rule30/BobbinLogicTailBoundaryBalanceRefill.lean), and
[Wire](../../../Rule30/BobbinLogicTailBoundaryBalanceWire.lean)
give the physical probe at relative tick 2,439 and ray n+3,718. This
version also requires the zero flag to select among six-key recharge
records. The four-state port above avoids that additional condition.

## A saved request and a generated NAND command

The first gate above exposes a low while the command is in progress.
A second design preserves the request as a complete twelve-tick pulse,
so another device can consume it after the mode has already changed.

At the input a four-mode register receives one timing pulse only if
armed. A single active-low command pin then selects the 40-ray header
0x63c27ee6f8 or 0x63c27ee6f9. All eight mode and input combinations
cross a common sequence of passive fields. Fixed delay corrections
cancel the baseline differences. At tick 464 and ray offset 702, the
register is reset on a high command and held on a low command. A pulse
remains exactly on the high command with an armed input. The unconsumed
tape after that point is identical in all cases.

Two different continuations use the saved pulse.

* The [four-state return](../../../Rule30/BobbinLogicTailBoundaryPulseStep.lean)
  samples the pulse at tick 479 and completes the phase-dependent mode
  update at tick 1051. The same record works whether a pulse was present
  or absent.
* A [selector](../../../Rule30/BobbinLogicTailBoundaryPulseSelect.lean)
  maps the four unmarked modes and the one marked mode to the ordinary
  inverted operand register. A following
  [arm](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairArm.lean)
  writes that value as one raw input of a new command receiver. The
  previous mode is discarded on this path.

The latter path gives a repeated NAND accumulator. The row compiler
takes an initial bit and a list of fresh operand bits. It never computes
the sequence of accumulator values. At each live command cut the current
accumulator is one cell. It drives the arm state of the pulse generator.
The fresh operand is a second cell, active low. The saved pulse carries
their conjunction, which the selector inverts to write the next command.

| Event in one instruction | Ticks from command | Rays from command | Raw value |
|---|---:|---:|---|
| Command | 0 | 0 | A |
| First gate | 7 | 6 | NOT A |
| Fresh operand | 419 | 637 | NOT B |
| New command | 1063 | 1599 | NOT (A AND B) |

For a program of length *n*, the finite patch has 77+1599n cells and
blank exteriors. Changing the initial accumulator changes only site −9.
Command *j* occurs at tick 42+1063j, site −34−536j. Its operand pin
occurs at tick 461+1063j, site −252−536j. In the clean run below, the
ten command values are `1101101010`. The tests separately perturb a
live pin after sampling it.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse 1 010010111
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_boundary_pulse.py
```

The same construction accepts an infinite operand stream. For any
eventually repeating stream the initial row is ultimately periodic.
This follows from returning the complete unread suffix after a block
of operands, even if its generated command has changed. The proof gives
a large finite bound on the period. It does not identify a short tile.
With every operand high, the command alternates forever. A diagnostic
change to one late command reverses all subsequent commands on this
one-bit clock.

This feedback returns one generated bit at a moving site. All fresh
operands still come from the prepared stream. In particular, the
arbitrary-length FIFO, conditional rear writer and stationary alarm of
the original program remain unconnected.

| Lean module | Main statement |
|---|---|
| [Pulse](../../../Rule30/BobbinLogicTailBoundaryPulse.lean) and [Path](../../../Rule30/BobbinLogicTailBoundaryPulsePath.lean) | One-pin classification and physical pulse gains for all eight cases |
| [Run](../../../Rule30/BobbinLogicTailBoundaryPulseRun.lean) | Exact saved request, reset and arbitrary continuation |
| [Nand](../../../Rule30/BobbinLogicTailBoundaryPulseNand.lean) | A result becomes the next command cell, with the rest of the receiver unchanged |
| [Program](../../../Rule30/BobbinLogicTailBoundaryPulseProgram.lean) | A single finite board and the raw command after every prefix |
| [Stream](../../../Rule30/BobbinLogicTailBoundaryPulseStream.lean) and [Clock](../../../Rule30/BobbinLogicTailBoundaryPulseClock.lean) | Infinite recurrence, common periodic exterior and permanent effect of a one-cell phase change |
| [Meet](../../../Rule30/BobbinLogicTailBoundaryPulseMeet.lean) and [Feed](../../../Rule30/BobbinLogicTailBoundaryPulseFeed.lean) | A three-trit count coincidence can start a NAND program, even with unconstrained cells beyond its last required input |
| [Raw](../../../Rule30/BobbinLogicTailBoundaryPulseRaw.lean) | A single exposed cell drives an inverted operand register in 85 ticks over 138 rays, with arbitrary cells on the other side |

## Connecting the register to stationary detection

[Home](../../../Rule30/BobbinLogicTailBoundaryPulseHome.lean) places a
seven-tick header after the register. In the
[one-cell board](../../../Rule30/BobbinLogicTailBoundaryPulseBoard.lean),
the bare input at site 56 first becomes its inverted marker in 85 ticks.
At tick 92, input zero enters the cycling Y phase and input one enters the
draining Z phase of the original five-rule Bobbin. All other initial cells
are identical, including the complete ultimately periodic western field
for a given size *d*. The east is blank. The
[alarm theorem](../../../Rule30/BobbinLogicTailBoundaryPulseAlarm.lean)
covers all times from tick zero. For the one input the stationary detector
fires at exactly

    92 + 86009 k + 952,   k ≥ 4(5d+9)+d+1.

For the zero input it remains silent forever. This example launches two
known source orbits. It does not implement a general program compiler.

A different
[terminal](../../../Rule30/BobbinLogicTailBoundaryPulseSentry.lean)
can follow **any** of the ordinary operand markers at a known time and
position. The western field is computed from timing and polarity. A
single resulting raw cell drives a fixed 193-cell detector. A false
result never fires, and a true result fires once. The
[NAND program](../../../Rule30/BobbinLogicTailBoundaryPulseSignal.lean)
uses this terminal at the end of any finite operand list. Its exterior
patterns are always alternating west and zero east. Its placement shifts
the earlier command coordinates by a length-dependent constant.

The [countdown adapter](../../../Rule30/BobbinLogicTailBoundaryPulseWatch.lean)
inserts up to nineteen copies so the eastern period-20 pattern stays in
the same absolute phase across inputs and programs.
[Watch.Program](../../../Rule30/BobbinLogicTailBoundaryPulseLoop.lean)
runs any finite list of legal threshold and reload operations on an
initial count *h*. Each operation waits *k* groups, tests *k* < *h* AND
*b*, and selects its own low or high reload. Every wait must satisfy
*k* ≤ *h* for the count actually present. A final threshold test chooses
the stationary alarm. The western installation and report date are
independent of the starting count and all intermediate choices.

These are finite instruction lists. The count may start arbitrarily
large, but each reload selects one of two literal numbers. A reusable
instruction that can carry a changing unbounded value into the next
decision remains open.

### Replay

The first command below watches seven physical transitions after the raw
pin enters Bobbin. It loads a finite prefix of the repeating field. The
other commands use the one-shot detector on the full periodic row. Add
`--scan` to sample its 193 cells at every tick through the report plus one.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_home 1
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_alarm 0 1
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_alarm 0 --reload
```

The [single-site diagnostic](../../../Rule30/BobbinLogicTailBoundaryPulseTrial.lean)
works at any operation after any legal prefix. In a separate run, assign
one gate cell to either value. The selected reload, each remaining legal
instruction and the stationary alarm then follow that choice. In the
one-reload example, an initial zero selects one and triggers at tick
227,648. An initial one selects zero and remains silent. Flipping only
the first gate cell at tick 40 reverses the outcome.

## A stationary clock that reports underflow

Three [Echo plates](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoOrbit.lean)
advance 1,896 rays in 1,368 ticks and subtract three units. A further
528 ticks consume eleven units on the unchanged stock. The sum is
exactly 1,896 ticks. This puts the next read at **the same physical site**
and subtracts fourteen units per beat. The [fixed
post](../../../Rule30/BobbinLogicTailBoundaryPulsePost.lean) at site −92
reads high at tick 220 and every 1,896 ticks thereafter until underflow.
The [second post](../../../Rule30/BobbinLogicTailBoundaryPulsePostFast.lean)
uses the same plate at its 408-tick read, which preserves the count.
This moves the observation to site −764 and tick 1,444 modulo 1,896.

There is also an asynchronous [25-cell detector](../../../Rule30/BobbinLogicTailBoundaryPulsePostBreak.lean)
at sites −795 through −771, in increasing order. Its word is
`0000100101010000010101101`. After twelve ticks on this word, the
leftmost ray changes value. This cannot happen in a region still
following the [undisturbed drive](../../../Rule30/BobbinLogicTailBoundaryPulsePostGuard.lean).
A separate [perpetual row](../../../Rule30/BobbinLogicTailBoundaryPulsePostLive.lean)
has the same observed waveform through all complete countdown beats
and never produces this word.

In the [one-cell pair](../../../Rule30/BobbinLogicTailBoundaryPulsePostPair.lean),
set the raw site 1,014 + 1,064m. Both rows use the same period-632
west and period-20 east, in common absolute phases. Zero leaves a
perpetual clock. One [changes the passive field into a marker](../../../Rule30/BobbinLogicTailBoundaryPulsePostPin.lean),
then [loads](../../../Rule30/BobbinLogicTailBoundaryPulsePostWire.lean)
56(m+1) pulses followed by the countdown fence. Lean proves silence
before T = 1,896(m+1) and detection at T + 1,440. These statements
allow earlier hits inside the final window. The command below scans
every tick through T + 1,444 on both rows. With m = 11 the active run
first matches at tick 24,192 and site −764 misses its thirteenth high
four ticks later.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_post 11
```

The selection here is a literal input at initialization. A running
program still has to produce the trigger without intervention.

### Can the alarm be tripped while the clock is running?

Yes, in a [one-site intervention](../../../Rule30/BobbinLogicTailBoundaryPulsePostLate.lean).
Shift the clock 584 cells east while leaving the detector where it was.
On every beat, at tick 1,896k, site −5 is high. In a separate run lower
just that cell. The detector sees its word 1,488 ticks later. The same
test works at every positive beat of a finite countdown. The original
run has no alarm through that date.

Only [seven pulses](../../../Rule30/BobbinLogicTailBoundaryPulsePostProbe.lean)
at the last 90 rays are needed. With the low input the plate
[emits four pulses and the fence](../../../Rule30/BobbinLogicTailBoundaryPulsePostTrip.lean)
before subsequent inputs can change the result. This is a reusable
[opportunity to switch](../../../Rule30/BobbinLogicTailBoundaryPulsePostRuntime.lean).
It establishes a causal port. It leaves open a command that physically
lowers the input during computation.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_post 11 --late
```

## A search for the first matching pair

A different row makes its own alarm decision. Store two bit strings
in parallel, with index zero nearest the detector. The [finite
theorem](../../../Rule30/BobbinLogicTailBoundaryPulsePostResult.lean)
says that the detector eventually fires **if and only if some index
holds a one in both strings**. Thus a blank intersection never fires,
even when the two strings each have many ones. The test uses an
unmodified Rule 30 orbit.

Each [976-cell record](../../../Rule30/BobbinLogicTailBoundaryPulsePostRecord.lean)
starts at physical site −683 + 976j and extends east. Read it in the
order a signal encounters the cells, east to west. The [first operand
uses 21 cells and the second uses 27](../../../Rule30/BobbinLogicTailBoundaryPulsePostAnd.lean).
Their codes occupy disjoint regions. The remaining 928 cells of every
record are identical.

| Input at a record | No fence coming in | A fence after q pulses, q ≥ 8 |
|---|---|---|
| 00, 01, 10 | Preserve the clock | Add 56 pulses |
| 11 | Send 54 pulses then a fence | Replace the count by 54 |

Each record passes at least eight pulses to the next, so the physical
test can always run. When several pairs match, the nearest [resets
the pulse count](../../../Rule30/BobbinLogicTailBoundaryPulsePostSearch.lean)
and every miss between it and the detector contributes one clock cycle.
For a nearest match at index j, the first 54 pulses take 648 ticks.
Lean proves silence for t < 648 + 1,896j and [a matching detector
word](../../../Rule30/BobbinLogicTailBoundaryPulsePostArrival.lean)
at t = 2,088 + 1,896j. This leaves the first trigger time within a
1,441-tick interval. No software test of the input is needed to
activate the clock.

The finite loader has the same period-632 and period-20 exteriors for
all lengths and inputs. [An infinite array](../../../Rule30/BobbinLogicTailBoundaryPulsePostArray.lean)
also works. Each finite observation depends on a finite prefix of the
records. The proof therefore includes an arbitrary static stream with
no match anywhere, for which the alarm stays silent forever. Arbitrary
infinite data would go beyond the fixed periodic background required
for the intended universality proof. Neither version supplies programs
that write new records while running.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_search 1011 0111 --limit 2
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_search 001 110 --repeat 101 010 --limit 12
```

The first replay sees its first match at index two and the detector at
tick 5,880. The second uses an infinite periodic continuation with no
match. Its sampled high at site −764 survives all thirteen tested beats.
The all-time silence statement comes from Lean.

## A synchronous lookup from a pulse count

The [lookup table](../../../Rule30/BobbinLogicTailBoundaryPulseTable.lean)
receives the same twelve-tick pulses Q followed by a 26-trit fence F.
It can answer an arbitrary Boolean question about the address i
carried by `Q^i F`. The **same single cell at the same tick** gives the
answer for all addresses and tables of one size.

| Addresses | Input strip | Output ray | Tick | Coverage |
|---:|---:|---:|---:|---|
| 0…7 | 794 | n + 793 | 580 | Lean checks all 256 tables |
| 0…15 | 2,084 | n + 2,083 | 1,478 | Native search checks all 65,536 tables. Lean verifies each supplied certificate, including parity |

Here n is the incoming ray and rays increase westward. In the ordinary
board based at zero, ray r at tick t is physical site t − r. The input
strip depends only on the table. Its address does not affect any of
the strip's starting bits. The later boundary history and the cells
farther west can be arbitrary.

Each Q pulse returns the strip to its initial contents after twelve
ticks. The first 12i ticks therefore leave the stored program intact.
The fence starts a different evolution. The strip creates a long train
of determined bits at its final ray. Its sample at elapsed tick
580 − 12i carries entry i of the three-bit table. Delaying that train
by 12i moves the chosen bit to tick 580 for every input. The
[mask proof](../../../Rule30/BobbinLogicTailBoundaryPulseLookup.lean)
tracks guaranteed ones and zeros separately once the known history
ends. A bit with neither guarantee may still influence later cells.
The proof requires a definite value at every chosen sample.

For three bits, 454 common cells are followed by twenty [choices
between two field words](../../../Rule30/BobbinLogicTailBoundaryPulseTableCodes.lean),
ten of each kind. These encode a whole function. Changing one table
entry may require replacing several choices. The
[four-bit checker](../../../Rule30/BobbinLogicTailBoundaryPulseTableWide.lean)
uses 26 choices, thirteen of each kind. The [native search](tail_lookup.cpp)
tests each candidate on the known boundary, then independently verifies
the full strip for every selected program. The kernel checks the smaller
catalog and the four-bit parity example. The native coverage test does
not depend on a saved catalog of four-bit solutions.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_boundary_pulse_lookup 0x96
c++ -std=c++20 -O3 -march=native research/bobbin/logic_return/tail_lookup.cpp -o /tmp/tail_lookup
/tmp/tail_lookup 8
/tmp/tail_lookup 16
```

With `--dump`, each native output line contains the function mask
followed by the choice word, both as decimal integers. The least
significant function bit is the answer at address zero. For example,
the four-bit parity mask 27,030 uses choice word 57,783,200. The
general checker covers any finite number of samples given a valid
program. A construction for every table size and a way to reuse the
full table after a read remain open.
