# Two generated slots drive the 13-tick receiver

A 19-cell sender drives the [stationary receiver](../meter_thirteen/README.md)
on a single unedited Rule 30 orbit. Two input cells are read, rewritten
as the two generated unary slots and read again. A one-cell mark test
at tick 8 combines the slots. The first `00100` at site −11 is the
physical alarm. It requires no knowledge of the mark tick.

Use the cyclic tag program **(1, 1, ε, ε)** with a mark on a high head
at phase 3. Each command drops the head, appending its phase's word
only for a high head. Both writes are conditional. The marked phase
has a high head precisely if both writes occurred.

| Input | After command 0 | After command 1 | At phase 3 | First 01 at 0, 1 | First 00100 at −11 | First 00 at −26 |
| --- | --- | --- | --- | ---: | ---: | ---: |
| 00 | 0 | ε | Already empty | Never | Never | Never |
| 01 | 1 | 1 | ε | Never | Never | Never |
| 10 | 01 | 1 | ε | Never | Never | Never |
| 11 | 11 | 11 | 1 | 13 | 33 | 74 |

The source itself eventually empties on **all** inputs. Only the
marked run empties the **receiver** queue. This example implements a
two-input AND via a fixed sequence of three source commands. It does
not provide an unbounded store, a reusable sender, or a detector for
arbitrary tag programs.

## Four physical snapshots

Put the phase-11 Canal field at all sites through zero. Place
`0x56c56 | (a << 5) | (b << 9)` at +1 through +19, low bit at +1,
for input `ab`. All sites from +20 onward are free. The same field
and padding serve all four inputs.

| Tick | Cell readings | Tape interpretation |
| ---: | --- | --- |
| 0 | +6 is a, +10 is b | Read the two original symbols |
| 1 | +7 is the complement of a, +9 is b | The old head is gone. Read b followed by a unary slot occupied iff +7 is low |
| 2 | +6 is a, +10 is the complement of b | Only generated entries remain. Emit a 1 for high +6, then a 1 for low +10 |
| 8 | +6 is low iff both slots were occupied | Dropping the first generated 1 leaves one more exactly on the marked run |

The tick-2 representation stores occupancy, with each occupied slot
carrying the symbol 1. In particular `10` and `01` yield different
physical slot patterns representing the same abstract tape. On
`00` the process has already stopped before the final sample.

On the marked run site +1 rises at tick 13. After the receiver's
singleton command the tail at −2 is low at tick 20. It becomes the
head at −6 at tick 26. At tick 33 the receiver is empty and the
occupancy cell at −11 misses its first high. The other three orbits
cycle forever on the receiver's two commands. Their permanent locks
are proved separately from the finite replays.

## Checking which data actually mattered

* Set either or both slot indicators on a fresh copy at tick 1.
  At tick 2 the two rewritten sites encode the selected values.
  Setting either or both again at tick 2 changes what will be read.
  Lean checks all **64** choices of input, first pair and second pair.
  In each history the final pair alone determines the mark and both
  alarms. No edit is needed when the choices agree.
* In a different diagnostic on each ordinary run, set **only +6 at
  tick 8**. A low always produces the report. A high silences both
  alarms forever, including on the original positive. This last
  suppression result is for the ordinary starting orbits. It is
  not asserted for histories already edited at ticks 1 or 2.

The [mark port](../../../Rule30/WatchHeadCanalMeterThirteenTwoPort.lean) also has
a standalone specification. At phase 6 through site 0 with +1 through
+5 equal to `00110` in increasing coordinate order, a low at +6 gives
the first `01` five ticks later, regardless of +7 and higher. A high
instead gives a normal singleton with packed value 22 after five ticks.
Permanent silence of a high branch needs more information about the
sender than those six cells alone.

## Replay and proofs

```sh
python -m research watch_head_canal_meter_thirteen_two
python -m research watch_head_canal_meter_thirteen_two --data 00 --first 01 --writes 11
python -m research watch_head_canal_meter_thirteen_two --data 11 --mark 0
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen_two.py
python -m research watch_head_canal_meter_thirteen_two --lean | diff - Rule30/WatchHeadCanalMeterThirteenTwoTable.lean
lake build Rule30.WatchHeadCanalMeterThirteenTwoResult
```

The [finite table](../../../Rule30/WatchHeadCanalMeterThirteenTwoCheck.lean)
includes both choices of the next unknown bit after every step.
[Switch](../../../Rule30/WatchHeadCanalMeterThirteenTwoSwitch.lean) covers
the pair assignments and the identity of the ordinary orbit.
[Mark](../../../Rule30/WatchHeadCanalMeterThirteenTwoMark.lean) checks the
isolated single-cell switch. [Result](../../../Rule30/WatchHeadCanalMeterThirteenTwoResult.lean)
proves the tape at every source sample, the logical mark criterion
and both alarm outcomes for arbitrary eastern continuations.
