# A reversing counter with a generated direction

The [signed counter](spindle_axle_dial_meter_turn_pulse.md) can use a
different eastern clock. One fixed initial header, a blank western tail
and a repeating 20-site eastern tail now run a control loop forever.
There are three independently writable cells at sites 6, 7 and 8.

Each **update** adds one when the direction is high or subtracts one
when it is low, modulo four. Each **hold** retains the counter and
reverses the direction exactly when the retained value is odd.
The clock alternates updates and holds. The value just written becomes
the input of the hold. The hold writes the direction of the next update.
Rule 30 supplies all of these operations on one row without resets.

| Poll | Tick | Operation | Input | Direction in | Direction after | Value after |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 156 | Hold | 1 | − | + | 1 |
| 1 | 12,444 | Update | 1 | + | + | 2 |
| 2 | 24,732 | Hold | 2 | + | + | 2 |
| 3 | 37,020 | Update | 2 | + | + | 3 |
| 4 | 49,308 | Hold | 3 | + | − | 3 |
| 5 | 61,596 | Update | 3 | − | − | 2 |
| 6 | 73,884 | Hold | 2 | − | − | 2 |
| 7 | 86,172 | Update | 2 | − | − | 1 |
| 8 | 98,460 | Hold | 1 | − | + | 1 |

This table uses three zero literals and starts with a hold. In general
the CLI takes literal cells `x y a` in order of sites 8, 7, 6. For a
hold start the first word has low bit `!x`, direction `y`, high bit
`a`. For an update start it has low bit `x`, direction `y`, high bit
`a XOR !y`. All register combinations are available in either mode.

## Which cells matter?

At poll `k` use `t = 156 + 12,288 k` and `j = t + 6`. The five cells
move one site right per tick.

```text
            j      j+1      j+2      j+3      j+4
t           high   dir      low      gap      update
t+1                         dir*     low′
t+2                         high′
```

The gap is clear during ordinary operation. The direction cell
`dir*` is the new direction on a hold. During an update this cell
is a transient value. Both output bits and the direction on a hold
become the corresponding inputs to the next visit.

Two independent interventions test this dependency.

1. Flip only the low input on a hold. The next tick produces the
   opposite direction. That change survives until the next update.
2. On an odd hold, let that first tick run normally and flip only
   the newly produced direction. The next update receives the
   **same two counter bits** and the opposite direction. Its output
   differs by two modulo four. The first example changes the update
   at tick 12,444 from 1 → 2 to 1 → 0. The complete altered trajectory
   still satisfies the update and hold laws thereafter.

There is an odd hold in every four polls. A comparison with a second
initial header proves the later states after a diagnostic edit.
The simulation of the intervention changes a single cell of the
original run, leaving the clock and the rest of the row intact.

## An incoming command

A finite train replaces the repeating tail by `1024 n + 1 + v` pads,
one q2 and zeros. Here `v` is a bit. Polls 0 through `n−1` are ordinary.
At poll `n`, an update gets an extra +1 precisely when `v=0`. The
incoming signal can change the displayed low and direction bits at
that poll, so the signed arithmetic is relative to the state expected
before contact. The gap is the literal extra-unit signal.

The signed two-record tape can drive this event from a generated
next-letter mark of the eight-phase construction. The clock's starting
phase comes from the length of the tape alone. It gives a scheduled
update when the mark first matters. Mark 1 supplies an ordinary signed
write. Mark 0 adds the extra unit. The shift from the earlier counter's
coordinates is intentional. This receiver launches directly at tick 0.

The small tape `00100` generates 1 at tick 55, site 1,355,112.
Changing that single cell leaves all 73 earlier polls identical.
At tick 897,180 the ordinary write is 2 and the altered write is 3.
The incoming signal changes the gap, the low bit and the direction
at this poll. No rewrite of the original row is needed for either trial.

## Running the examples

Build `orbit_fast` and run these commands from the repository root.
Each line comes directly from ordinary Rule 30 evolution. A diagnostic
flip is applied immediately after sampling its tick.

```sh
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0 --flip low
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0 --flip direction
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0 --finite --count 3
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0 --source 00100
python -m research.track.spool.spindle_axle_dial_meter_turn_tempo 0 0 0 --source 00100 --flip source
python -m unittest discover -s tests/python/track -p 'test_track_spool_spindle_axle_dial_meter_turn_tempo.py'
```

## Formal scope

The Lean module prefix is `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempo`.

- `Clock`, `Contact`, `Cycle`, `Input` and `Run` establish the 12,288-tick
  return by checking 128 consecutive 96-tick segments for each of
  the 16 states. The tests regenerate both clock witness tables.
- `Endless` (the theorem `Tempo.infinite`), `Write` and `Loop`
  give the all-time execution, actual writes, direction feedback and
  eight-poll return. At four polls the direction flips and the low bit
  is unchanged. The high bit flips exactly if the old low bit was high.
- `Shadow` (the theorem `Tempo.reload`), `Cause` and `Decision`
  certify continuation under replacement of any register and the
  single-cell tests above.
- `Stock`, `Modify`, `Signal` and `Verdict` handle a general signed source,
  including interventions on an actual generated mark. `Program`
  couples this to the bounded cyclic-tag observations. `Fixed.first`
  and `Fixed.cause` specialize the result to the fixed eight-phase source.

The arithmetic loop alone is finite-state. Its decision depends on
parity, which flips on either signed update. An incoming command has
one certified terminal contact so far. There is no proof of another
synchronized visit after that contact, no unbounded source instruction
stream and no intrinsic fixed-site halt alarm for this construction.
Selecting an indexed source snapshot still occurs at initialization.
