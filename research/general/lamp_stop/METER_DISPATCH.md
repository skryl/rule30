# A generated two-input signal starts a calculation

Write two independent request streams and a program into the initial
row. Site zero reports a result **if and only if** some slot has
both requests high. The nearest such slot starts a true carry. Jobs
execute in order from that slot back to zero. The carry and an
unbounded pulse count travel through every job on that one orbit.

If no pair is high, the detector stays silent forever. Each request
stream can still be nonzero and the arithmetic instructions can be
arbitrary. The [all-time proof](../../../Rule30/LampStopMeterDispatchAlarm.lean)
covers infinite streams as well as finite inputs on fixed periodic
backgrounds.

The first of two eight-tick words on column zero reports the final
carry. `01001001` means zero and `11010100` means one. Counting the
elapsed ticks can additionally recover the number of pulses. The
word itself is local. A single selection starts a return pass. This
does not yet show repeated execution in which an earlier pass
writes or selects its own next request.

## The switch

The [152-cell switch](../../../Rule30/LampStopMeterDispatch.lean)
uses the same 14-cell and 20-cell letters as the pulse counter. The
first writer controls cells 49 through 64 and the second controls
cells 69 through 126, counted from the east end starting at zero.
No cell depends on both requests at installation. The program has
its own field of width L immediately west of each switch.

| Request A | Request B | Action |
| --- | --- | --- |
| 0 | 0 | Pass either carry and add eight pulses |
| 0 | 1 | Pass either carry and add eight pulses |
| 1 | 0 | Pass either carry and add eight pulses |
| 1 | 1 | Start a true carry with four pulses, independently of the east |

Each job consumes the current carry, adds a nonnegative duration to
the pulse train, and writes the next carry. The
[installation](../../../Rule30/LampStopMeterDispatchBoard.lean) and
[execution](../../../Rule30/LampStopMeterDispatchRun.lean) proofs
allow any equal-width job family with certified transitions for both
inputs. Examples include an empty job, an
[800-cell arithmetic digit](METER_STATIONARY.md), or a sequence of
such digits. Pulse duration includes the base cost, so both positive
and negative arithmetic corrections are available.

## Two generated cells control the result

Number the slots from zero at the receiver. In slot k let E be
`20 + (152 + L)(k + 1)`. At tick 8, site E − 66 equals
`!(A[k] && B[k])`. At tick 12, site E − 69 also equals this NAND.
All slots form these values in parallel, with no assumptions about
the rest of either stream.

The following are separate diagnostic runs, each with exactly one
changed pixel. The ordinary execution has no interventions.

* Clear the generated high at tick 8 in any slot of a disjoint input.
  The change starts exactly that slot's calculation on the formerly
  silent board.
* Raise the generated low at tick 12 in the first jointly selected
  slot. The return now begins with a false carry and five pulses.
  The same jobs execute with that new state.
* Change a returning carry pixel in any traversed switch. All the
  later jobs use the opposite carry at that entry, with the pulse
  count preserved through the intervention.

Lean verifies [the raw NANDs](../../../Rule30/LampStopMeterDispatchPixel.lean)
and [their effects](../../../Rule30/LampStopMeterDispatchEdit.lean).
An [auxiliary initial patch](../../../Rule30/LampStopMeterDispatchPatch.lean)
is only used to prove that the **entire row** at the diagnostic tick
is equal away from the one changed cell. The replay edits the real
cell directly. [The carry theorem](../../../Rule30/LampStopMeterDispatchCarry.lean)
covers every traversed switch.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.meter_dispatch 1011 0101 10+ 10+ 10+ 10+
python3 -m research.general.lamp_stop.meter_dispatch 1011 0101 10+ 10+ 10+ 10+ --divert
python3 -m research.general.lamp_stop.meter_dispatch 1010 0101 10+ 10+ 10+ 10+ --fire 3
python3 -m research.general.lamp_stop.meter_dispatch 1011 0101 10+ 10+ 10+ 10+ --carry 1
python3 -m unittest tests.python.general.test_lamp_stop_meter_dispatch
lake build Rule30.LampStopMeterDispatchCarry
```

| Run | Pixel changed | First word ends | Carry |
| --- | --- | ---: | ---: |
| Ordinary | None | 6292 | 1 |
| Divert | Tick 12, site 3759 | 6432 | 0 |
| Disjoint, then fire | Tick 8, site 3762 | 6292 | 1 |
| Change a returning carry | Tick 1230, site 3152 | 6342 | 0 |

With the same `10+` instruction in all slots and nearest joint
request m, the ordinary end tick is `1522 + 1590m` and the diverted
end tick is `1572 + 1620m`. The extra waiting time grows without a
fixed bound. The [replay](meter_dispatch.py) also supports any number
of instructions in a job. Enter them together, for example `10+00-`,
and use the same job length for each slot.
