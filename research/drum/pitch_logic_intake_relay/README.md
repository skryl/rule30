# Two independent bits on three interleaved return paths

Three transmissions can be in flight on the same 54-block clock.
Two carry independent inputs. The third carries their parity. Each
source lamp controls the front at its own affine return date, after
two other receipts. For all four assignments the unmodified Rule 30
orbit satisfies the same [nine-way card](../pitch_logic_nine/README.md)
equations and the same receive equation.

Only the initial cells +15 = a and +54 = c vary. The background
works with any eastern continuation from +2,533. The first three
active slots are 0, 2 and 4. For every n ≥ 0 the next visit on that
same path is

    s(n+3) = P + 9 s(n) + 8

where P is any nonnegative integer fixed at initialization. With P = 1
the first six visits give the following readings.

| Slot | Front | Rear | Next slot on same path |
|---:|---|---|---:|
| 0 | c | a | 9 |
| 2 | a | a XOR c | 27 |
| 4 | a XOR c | c | 45 |
| 9 | c | a | 90 |
| 27 | a | a XOR c | 252 |
| 45 | a XOR c | c | 414 |

The front at slot 45 is a raw cell at tick 99,467 and site −45,901.
All visits use the same rotating pair of bits. The three values of
that pair are (c, a), (a, a XOR c) and (a XOR c, c).

## Every slot is observed

Let X and Q denote the front and rear. Let D and A denote the data
and report lamps, indexed by k from 0 through 8.

| Reading | Tick | Site |
|---|---:|---:|
| X(j) | 4,697 + 2,106j | −2,161 − 972j |
| Q(j) | 4,697 + 2,106j | −2,158 − 972j |
| D(j,k) | 4,783 + 2,106j + 234k | −2,197 − 972j − 108k |
| A(j,k) | 4,822 + 2,106j + 234k | −2,215 − 972j − 108k |

Every slot has the observations of a stop card with toggle on and side 2.
All 53 interior pins are low. The following equations hold together.

    X(i) = 1 iff (i = 0 and c = 1)
                 or (i = 2 and a = 1)
                 or (i = 4 and a XOR c = 1)
                 or there exist j,k with D(j,k) = 1 and i = P + 9j + k
    Q(0) = a
    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k = 8)
    A(i,k) = X(i) AND (k = 0) AND NOT Q(i)

The initial parity comes from the two earlier transfers. There is
no third independent input cell. Inactive slots still expose the
current rear phase.

## Testing the physical connection

At an eligible source j set only D(j,8) to v. This is the single
cell at tick 6,655 + 2,106j and site −3,061 − 972j. Let q = Q(j).
With the same commands, the next three active slots have the following
readings.

| Receipt after the edit | Front and last data lamp | Rear |
|---|---|---|
| First | q | q XOR v |
| Second | q XOR v | v |
| Third, at P + 9j + 8 | v | q |

Thus the source controls the returning bit while preserving the
second independent bit. The intervening parity also changes when the
source changes. The edited trajectories are separate checks of the
connection. The original receive law above needs no edits.

The [single-path delivery](../pitch_logic_intake_delay/README.md) exposes
the last data bit. Here just two operations change, at zero-based
blocks 46 and 47 of the last quiet slot before a receipt. Operations
10 and 8 replace two copies of 2. This exposes the previous phase.
The ordinary live card, waiting slots and physical lamp contact are
unchanged. The hidden packet stores the pair (front XOR rear, rear)
for the upcoming visit. The new delivery decodes that pair.

## Proof and replay

- [Relay](../../../Rule30/DrumPitchLogicIntakeRelay.lean) verifies the commands,
  all visible samples and the one-cell write.
- [RelayRoute](../../../Rule30/DrumPitchLogicIntakeRelayRoute.lean) proves the
  returned packet at arbitrary gaps, including the two intermediate packets.
- [RelayDates](../../../Rule30/DrumPitchLogicIntakeRelayDates.lean) orders the
  three paths and separates consecutive visits.
- [RelayOrbit](../../../Rule30/DrumPitchLogicIntakeRelayOrbit.lean) connects
  the two initial cells to the rotating pair and proves the raw coordinates.
- [RelayWire](../../../Rule30/DrumPitchLogicIntakeRelayWire.lean) proves the
  single-cell control test at every visit.
- [RelayAffine](../../../Rule30/DrumPitchLogicIntakeRelayAffine.lean) proves
  the infinite law in Relay.literal and its finite-horizon version
  in Relay.finite.

The infinite controller schedules the increasingly sparse receipt dates
in advance. For each preselected finite horizon an ultimately periodic
western supply suffices through that horizon. The construction stores
two independent bits. Arbitrary queues, independent branching and
detection at a stationary site remain open.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_relay --count 6
python -m research drum_pitch_logic_intake_relay --input 10 --write 0 1
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_relay.py -v
```

The count is the total number of active visits across all three paths.
The replay checks one ordinary light cone per input, including command
words, register packets, front and rear cells, and all sampled lamps.
The optional write changes the named source just after sampling it.
