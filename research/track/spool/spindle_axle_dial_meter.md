# Reading signed time inside Rule 30

An [in-place Boolean write](spindle_axle_dial.md) can add one to a signed
register, subtract one or leave it unchanged, depending on the bit actually
produced. The register is the advance or delay of a travelling trit.
An independently installed four-phase plate reads the low two bits of
that register. It adds the final Boolean state, emits three raw result
bits including carry, and uses the low pair to control another physical site.

A ten-site word identifies the event locally. The observer checks the same
ten moving rays from tick zero. No arrival date or prefix count is needed.
The proof permits all finite register lengths and arbitrary signed totals.
The arithmetic gate itself tests zero **modulo four**. Exact signed counts
are represented by the pulse timing. Reading that full count numerically
requires measuring the elapsed time.

## What executes

A record has a hexadecimal [truth table](spindle_axle_bank.md#the-16-operations),
a literal operand and a sign. For example `60+` XORs with zero and counts
the result positively. An operation takes 3296 sites.

1. The incoming state and the literal determine the new Boolean state.
   The physical control at offset −1227 is written at record age 821.
2. A two-command delay stage preserves the new state. On a one it takes
   12 extra ticks for `+`, 12 fewer ticks for `-`, and nominal time for
   `.`. On a zero the time is nominal for every sign.
3. The next record receives that same state. The terminal trit arrives
   at the end of all the records after `base + 12*count` ticks, where
   `base = start time + 2184*record count + 228`.

Changing just one computed site at age 821 gives the arrival date, trit
and measured arithmetic of the opposite operand in that record. All
other operations and the receiver remain physically unchanged.

## The arithmetic plate

In moving coordinates `j` denotes ordinary site `j+t` at tick `t`. Put
`j` at the terminal trit's western edge. The interval from `j−48` to
`j−25` has four possible words, packed with its westernmost site first
in the low bit. At each twelve-tick seam it advances one step.

```text
348cf6 → 3a9cb0 → 32aaef → 3f19fe → 348cf6
```

The 24 cells immediately to its east return to `1c4071` at every seam
through arrival. The initial plate phase cancels the nominal time and
depends only on geometry. Any continuation west of the plate is allowed.
The concrete combined board has two blank outer backgrounds.

Let `d = count mod 4`, `b` be the final Boolean state, `m = d+b` and
`t` the actual arrival. The following readings occur on one orbit.

| Tick | Moving site | Raw value |
|---|---|---|
| t | j−29 | Low bit of d |
| t | j−45 | High bit of d |
| t+26 | j−29 | Low bit of m |
| t+26 | j−30 | Middle bit of m |
| t+26 | j−32 | Carry bit of m |
| t+26 | j−27 | b |
| t+27 | j−31 | Previous value XOR the predicate `m mod 4 ≠ 0` |

Flipping either of the low two generated result bits at tick `t+26`
changes the update at `j−31` exactly when the other generated bit is zero.
That downstream use follows from the Rule 30 local update.

## Finding the event without a schedule

Translate the initial row so that the ten rays from `j−36` through
`j−27` start at zero. Read the ordinary sites `r` through `r+9` on
every tick `r`. The first occurrence of **any** word below is at
`r=t+27`. Every earlier tick, including the ticks between twelve-tick
seams, is excluded in Lean. The same statement holds after the
one-cell operand experiment with its changed arrival date.

| d | b = 0 | b = 1 |
|---|---|---|
| 0 | 1011001111 | 0001011000 |
| 1 | 1011011011 | 0110100100 |
| 2 | 1000110111 | 1101110000 |
| 3 | 0110100011 | 1010101100 |

The pattern is a first-arrival readout on a moving diagonal. It reports
a completed arithmetic operation. Later occurrences are unrestricted.
A stationary all-time halt signal for an unbounded cyclic tag computation
remains open. The [infinite Boolean stream](spindle_axle_dial_stream.md)
is a separate construction. Its periodic command stock does not include
this terminal receiver.

## Replay and proofs

```sh
python -m research.track.spool.spindle_axle_dial_meter 00100 1 60+ 60+ 60+
python -m research.track.spool.spindle_axle_dial_meter 00100 1 60+ 60+ 60+ --change 1
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter
```

The first run reaches `1010101100` at tick 13263. The count is three,
the trit adds one and the carry is one. Both low bits are zero, so the
next target stays put. Changing the middle computed site gives
`1011011011` at tick 13239. The count is one, the trit adds zero and
the target toggles. The [accelerated replay](spindle_axle_dial_meter.py)
searches every tick through an upper bound from the number of records.
Only the optional edit experiment calculates where to intervene.

* [Meter](../../../Rule30/TrackSpoolSpindleAxleDialMeter.lean),
  [Clock](../../../Rule30/TrackSpoolSpindleAxleDialMeterClock.lean) and
  [Wire](../../../Rule30/TrackSpoolSpindleAxleDialMeterWire.lean)
  prove the phase update, addition and next gate.
* [Board](../../../Rule30/TrackSpoolSpindleAxleDialMeterBoard.lean),
  [Count](../../../Rule30/TrackSpoolSpindleAxleDialMeterCount.lean) and
  [Use](../../../Rule30/TrackSpoolSpindleAxleDialMeterUse.lean)
  connect the actual generated bit, arbitrary signed writes and their
  one-cell interventions.
* [Stamp](../../../Rule30/TrackSpoolSpindleAxleDialMeterStamp.lean),
  [Event](../../../Rule30/TrackSpoolSpindleAxleDialMeterEvent.lean) and
  [EventChange](../../../Rule30/TrackSpoolSpindleAxleDialMeterEventChange.lean)
  certify first occurrence at every possible delay.
* [Monitor.scanned](../../../Rule30/TrackSpoolSpindleAxleDialMeterMonitor.lean)
  joins the original fixed eight-rule first-command snapshots, timing,
  raw arithmetic, edits and first local observations on the same row.
