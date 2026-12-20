# A generated third signal and a common periodic background

A two-bit [Watch packet](spindle_watch_four.md) can now meet a
fresh single-site control at an instruction. In one count operation
the ordinary packet becomes **identical** for two different inputs.
An extra cell generated alongside it decides the next output.
Flipping just that cell reroutes the rest of the program.

The same period-334 western background and all-zero eastern
background work for every finite program, drive input, waiting bit,
gate sequence and waiting duration. The final two-bit answer travels
indefinitely in the same run of Rule 30.

## Reproduce the branch

```sh
python -m research.track.spool.spindle_watch_rail 0 0 c0 0123
python -m research.track.spool.spindle_watch_rail 0 1 c1 0123
python -m research.track.spool.spindle_watch_rail 0 1 c1 0123 --hidden 0
python -m research.track.spool.spindle_watch_rail 0 1 c1 0123 --control 0
python -m unittest tests.python.track.test_track_spool_spindle_watch_rail
```

The first two arguments are the waiting bit and the drive. A default
Watch sweep produces the initial state at tick 1650. In these runs
the initial state number q equals the drive. The first instruction
is a saturating count and `0123` is a complete identity operation.

| Drive | Count control | Ordinary packet after 18 ticks | Extra rays 12, 13 | Next q after 15 more ticks |
| ---: | ---: | --- | --- | ---: |
| 0 | 0 | `000000000011` | `00` | 0 |
| 1 | 1 | `000000000011` | `01` | 2 |
| 1 | 1 | `000000000011` | `01` then diagnostic flip to `00` | 0 |

The first two runs use different initial inputs. The third run
starts from the **exact same row as the second** and edits a single
cell after measuring it at tick 1668. All twelve ordinary packet
sites still agree. The altered result passes through the next
instruction and every future repetition of the final carrier.
`--control` instead flips the fresh control at the beginning of an
instruction. Edits are counterfactual tests and never part of the
ordinary run.

## Instructions

The four-state register holds q = 2a + b with physical bits a and b
in the [standard encoding](spindle_watch_four.md#a-compiler-for-all-256-updates).
Each row below specifies frame displacement to the west.

| CLI | Sites | Ticks | Effect |
| --- | ---: | ---: | --- |
| Four digits | 69 | 42 | Replace q by digit q in an arbitrary table |
| `t0`, `t1` | 98 | 60 | Keep a, toggle b if a is zero and the fresh control is one |
| `c0`, `c1` | 52 | 33 | Return min(2, q + control) |
| `s0/n`, `s1/n` | 52 + 32n | 33 + 18n | Store for 2n relays, then finish the count |
| `wait` | 4 | 2 | Swap operands twice |

For a toggle or a count whose incoming packet begins at frame site
J, the extra control is at J − 5. At tick 18 of the instruction,
the first plate has produced a 14-site record at J − 29. All eight
input triples have different records. The low twelve cells already
form a standard packet. The following count plate uses the high
cells as well. Three adjacent output sites at offsets 11 through 13
give `101` exactly when the incoming state was one and the extra
control was one. In a sequence of counts starting at zero, this is
the first event that saturates the counter.

The program places the desired controls in advance through an inverse
calculation. Changing a control in the program can change several
initial cells. At the time of use, one literal site is sufficient
to change that control with no effect on subsequent program stock.
The later high site is a generated result of the first plate.

## Carry the generated site before using it

```sh
python -m research.track.spool.spindle_watch_rail 0 1 s1/3 0123
python -m research.track.spool.spindle_watch_rail 0 1 s1/3 0123 --hidden 0 --relay 3
```

The storage form of a count adds two 9-tick relays for each unit of
delay. The final count record is unchanged for all eight input triples.
For a starting state q equal to the control, the twelve-site ordinary
packet stays at `0xc00` throughout. The extra ray at offset 13 keeps
the bit at every relay, even when the delay is arbitrarily large.
A single edit at **any** relay boundary changes the later count and
all subsequent processing uses that value. In the second example, the
probe shows one through relay 3 and zero from relay 4 onward.

The stored signal travels with the packet. The number of relays is
set when assembling the program. This gives a variable delay for a
single signal. It leaves open how to feed an arbitrary rewritten queue
back into a future instruction.

## One pair of tails

The western background has period 334. Read the western cell as
bit zero of a packed integer. At frame site i, use bit `i mod 334`
of the constant `CARRIER` in [the simulator](spindle_watch_rail.py).
For a frame site i, the ordinary site at tick t is i + t.

Nine ticks move the periodic background sixteen sites west in the
frame. At the packet boundary its next sixteen sites implement a
swap of the two operands. Repeating the swap twice restores the
whole ordinary packet, advancing fourteen ordinary sites west.
This works for every eastern continuation outside the packet.

The assembler inserts at most eight waits to make the total time
T through the finite program divisible by nine. It places the final
packet at frame site −16(T/9). The pure background evolved for T
ticks has exactly the required phase there. Each intermediate
phase contains `010`. That word fixes a predecessor cell even when
the eastern boundary is unknown. Working west from that predecessor
determines the entire earlier half-line. Repeating this argument
shows that the initial row agrees with the same absolute background
to the west of −16(T/9) − 336T. The Python implementation stops the
inverse calculation earlier when two adjacent full temporal columns
already agree with the pure carrier. Only the finite patch between
the tails is input-dependent.

## Scope

The live inter-instruction register has four states. A generated third
signal can affect later behavior, and the answer does not need a
reload to keep traveling. A finite list of initial controls is still
supplied by the encoder. No theorem here writes an arbitrary new
stream of controls to replace it. The three-site crossing mark is
a local event at the moving packet. It does not give a fixed-site
alarm equivalent to arbitrary tag-system halting.

## Lean results

The files under `Rule30/` share the prefix `TrackSpoolSpindleWatchFour`.

| Modules | Scope |
| --- | --- |
| [Third](../../../Rule30/TrackSpoolSpindleWatchFourThird.lean), [Edit](../../../Rule30/TrackSpoolSpindleWatchFourThirdEdit.lean) | Eight distinct records, conditional toggle and a literal control with unchanged western continuation |
| [Meter](../../../Rule30/TrackSpoolSpindleWatchFourThirdMeter.lean), [Hidden](../../../Rule30/TrackSpoolSpindleWatchFourThirdHidden.lean), [Series](../../../Rule30/TrackSpoolSpindleWatchFourThirdSeries.lean) | Saturating counts, alternate extra-ray branch and any stream of count operations |
| [Rail](../../../Rule30/TrackSpoolSpindleWatchFourRail.lean), [Run](../../../Rule30/TrackSpoolSpindleWatchFourRailRun.lean), [Sync](../../../Rule30/TrackSpoolSpindleWatchFourRailSync.lean) | Exact carrier, eternal swap and common western predecessor |
| [Stock](../../../Rule30/TrackSpoolSpindleWatchFourRailStock.lean), [Program](../../../Rule30/TrackSpoolSpindleWatchFourRailProgram.lean), [Start](../../../Rule30/TrackSpoolSpindleWatchFourRailStart.lean) | Loaded finite instructions, fixed backgrounds and retention |
| [Cause](../../../Rule30/TrackSpoolSpindleWatchFourRailCause.lean), [Input](../../../Rule30/TrackSpoolSpindleWatchFourRailInput.lean) | Generated extra-site and control interventions after arbitrary program prefixes, including all following instructions and infinite transport |
| [Delay](../../../Rule30/TrackSpoolSpindleWatchFourRailDelay.lean), [DelayCause](../../../Rule30/TrackSpoolSpindleWatchFourRailDelayCause.lean) | Arbitrary storage duration, the full restored count record and an intervention at any relay boundary |

## From transport to a queue

The [two-slot cyclic tag queue](spindle_watch_fifo.md) uses a wider
packet to implement every transformation of the seven tapes up to two
bits. Its compact live loop carries a generated second bit through any
chosen number of transports and then consumes it as the next head.
