# A stationary detector downstream of a two-counter zero test

Run the [nine-label transfer](../counter_stop/README.md) on
arbitrary nonnegative X,Y. Watch **0011 at physical sites −2 through 1**
at every ordinary Rule 30 tick. The first Y-zero marker occurs after
2Y actual DECJZ and INC instructions. It writes the live direction
bit and sends the signal that changes a second bit at the receiver.

**On every halting input, erasing only the two adjacent copies of that
marker at tick 2Y prevents the detector from ever firing.** Everything
through the preceding 2Y instructions stays intact. A separate
one-site edit at the completed write reverses the detector outcome
for either parity. These interventions are diagnostics. The simulation
runs without edits on one row with a fixed period-143 left exterior
and blank right exterior.

| Initial Y | Source | Receiver at tick T | First detector event |
|---|---|---|---|
| Odd | Halt after 2Y+1 ticks and as many instructions | 1 changes to 0 | 209T+26 |
| Even | Cycle through both transfers indefinitely | 0 changes to 1 | Never |

The source program is fixed. Its transfer alternates two Y-test
labels on successful decrements. The odd label branches to halt on
zero. The even label starts the X transfer. Its total register mass is
bounded by the input. Both the initial parity and the duration of the
first transfer are predictable from the input, and the encoder times
the receiver for that transfer. General program dispatch and an alarm
for an unknown future halt time remain open.

## Timing

Use the same level-zero layout as the [first detector](../counter_stop/README.md).
At mass N=X+Y let P be its spacing, S and F its first and last ages,
r=−D(i) its active ray and a=−D(i+1) its auxiliary. Coordinates move
one site to the right per tick. The final marker starts at w=−2F
and occupies both w and w+1. The receiver is reached after L ticks.

```text
L = floor((−a−1)/2) − F + 1 = ceil((w−a)/2)
T = 2Y + L
B = 13 + 104T
```

At tick zero ray a is physical site B−T. Ray r carries the direction,
and r+2 is high precisely at a live zero. After 2Y ticks the empty Y
test sees that high flag. The next direction bit is the old direction
XOR the flag. Across the clear gap to a the same marker toggles the
auxiliary at tick T, at physical site B. At this tick sites B−7 through
B−1 contain 0000110 and the wall below is at its receiving phase.
The [stationary shield](../../../Rule30/CompassQueueFlareShield.lean) tolerates
arbitrary data above B. A low bit at B gives a first hit exactly 2B
ticks later. A high bit gives permanent silence. The earlier wall
phases exclude all prior hits.

## Direct input construction

[The encoder](../../../Rule30/CompassGrowthCounterWaveSeed.lean) uses two pieces.

1. Evolve one pulse in the moving frame to time 2(Y+2)P+S+2X and
   retain the initial suffix from a through 0. The extra 2P relative
   to the first detector complements the auxiliary, preserving every
   higher ray. It therefore holds Y mod 2 during the first transfer.
   Complementing this one reading in the observer restores the old PC
   convention. No row is changed by the observer.
2. Fill the lower guard using T, the initial auxiliary bit b and the
   distance parity c=(w−a) mod 2. At the receiving phase use the
   fixed wall and its seven-bit prefix. Number cells by positive
   distance d below a. For each reverse step k from 0 to T−1, recover
   the preceding lower cells in increasing distance order.

```text
v[0] = b
v[1] = u[1] XOR (b OR (c AND k=0))
v[d] = u[d] XOR (v[d−1] OR v[d−2])    for d ≥ 2
```

No step reads u[0]. The construction never needs the completed
write or a trace of source instructions. Until the write, ray a
equals b. Its upper neighbor stays blank except at the final
preceding tick for odd distance. That proves the recurrence, which
is the moving Rule 30 update solved for the lower bit. For b=1 the
guard depends only on T. The same masking also prevents the deleted
marker from disturbing any cell below B when the diagnostic reaches
the receiver. The finite patch starts at site 6. The left exterior
is the same for every input because 104+71−32 is 143.

## Replay and proofs

```sh
lake build Rule30.CompassGrowthCounterWaveSeed
python3 -m unittest discover -s tests -p test_compass_growth_counter_wave.py
python3 -m research compass_growth_counter_wave 2 3
python3 -m research compass_growth_counter_wave 2 2
python3 -m research compass_growth_counter_wave 0 9 --rounds 0
```

For (2,3), tick 6 sees testY1 with (5,0) and marker sites 846,847.
The machine halts at tick 7, site 845 receives zero at tick 8, and
the first stationary hit is at tick 1698. For (2,2), the first
transfer continues to testX0, the receiver gets one at tick 6,
and the detector stays silent. Reversing just that write gives a
first hit at tick 1280.

The replay samples every detector tick through at least the predicted
arrival, compares each instruction to independent source semantics,
and runs both diagnostics separately when appropriate. The marker
diagnostic keeps the full light cone of every inspected site.
`--rounds 0` checks only the first transfer and the detector, avoiding
the long return windows. Infinite silence is proved in Lean.

All names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave`.

| Theorems | Claim |
|---|---|
| `preserved`, `aligned`, `loop`, `On.live` | All live rays, instructions, both values and sample delays |
| `written`, `decision`, `erase` | The live final Y test, both physical writes and their cancellation |
| `safe`, `signal`, `quiet`, `duration` | No early hits, exact first hit and permanent silence |
| `simulation`, `prepared`, `correct` | A [Two.Realizes](../../../Rule30/TwoMachine.lean) witness with the fixed detector |
| `mask`, `suppressed`, `causal`, `one_site` | Marker deletion silences the detector forever and one receiver edit reverses either outcome |
| `controls`, `same_guard`, `identical`, `direct_correct` | The direct encoder needs no completed write and gives the same orbit |
