# A live register starts a two-speed count

A four-cell register executes a prescribed finite list of instructions on
ordinary Rule 30 ticks. Every round it writes a neighboring bit and uses
that generated bit to choose its own next state. Its final emission starts
one of two growing pulse trains on the **same homogeneous western stock**.
A single sampling grid then sees either a first missing high or uninterrupted
highs forever. The register and the pulse counter occupy the same untouched
orbit. The construction uses a preselected number of register rounds.

This is a clocked observation of a moving raw cell. The observer knows when
the register has finished. There is no guarantee for samples before that
time, or after the first missing high on the countdown path. Neither a
stationary alarm nor an autonomous termination test for the Bobbin queue
follows.

## Coordinates and replay

Ray `n` at tick `t` is ordinary site `t−n`. The integer words in the
certificates have their least significant bit at the lowest ray.

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twin_race 000
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twin_race.py'
```

The replay compiles the instruction words once, before choosing the initial
register. Inverse sweeps only prepare that fixed stock. An ordinary forward
runner, using AVX-512 when available, produces the emissions and monitor
samples. The tests also check the raw stock, a Python reference run and
separate single-cell interventions.

For command string `000` the initial register determines the following
emissions at ticks 14, 2024, 4034 and 6044. The monitor samples at ticks
7998, 9993 and 11988.

| Initial state | Emissions | Monitor |
| --- | --- | --- |
| 0 | 0101 | 110 |
| 1 | 0000 | 111 |
| 2 | 0000 | 111 |
| 3 | 1010 | 111 |
| 4 | 0000 | 111 |

## The register

The four bits at rays 2 through 5 encode the state. All continuation bits
from ray 6 onward are common to all initial states. The five-state
instruction set can realize every permutation and every total map of the
five states. This experiment uses the following particular transitions.

| State | Raw code (hex) | Emitted bit | Payload | Next with command 0 | Next with command 1 |
| --- | --- | --- | --- | --- | --- |
| 0 | 2 | 0 | 2 | 3 | 4 |
| 1 | 5 | 0 | 3 | 4 | 0 |
| 2 | 9 | 0 | 3 | 4 | 0 |
| 3 | b | 1 | 4 | 0 | 4 |
| 4 | 1 | 0 | 3 | 4 | 0 |

The emission record takes 14 ticks. It writes a four-bit payload and the
adjacent test bit `state == 3`. The next eight ticks use that very bit
as the low cell of a branch word. A low bit passes the payload untouched.
A high bit maps payloads 0 through 4 to 4, 0, 0, 4, 0 respectively.

A fixed sequence of 163 three-cycles and two swaps, followed by one
independently selectable branch, completes each round in exactly 2010
ticks across 2852 rays. The second branch chooses the command column.
After `k` rounds, another normal emission record writes the terminal bit
`v`. The finite program length determines when this happens. The contents
of the register determine the value.

For every `0 ≤ i ≤ k`, the generated bit is at tick `14+2010i`, site
`−13−842i`. The last one feeds a 19-ray adapter. At tick `18+2010k` all
stock from ray `47+2852k` onward is literal repetitions of the same 713
bits, called MINUS. The western side at tick zero is also ultimately
periodic with a **common** 713-bit exterior. Every phase of MINUS resets
all three inverse carries within one word. This gives a rigorous though
loose bound of one additional 713-bit word per tick of prehistory. The
replay detects synchronization directly and starts repeating as soon as
the carry profile agrees.

## How one high goes missing

MINUS preserves the two possible markers at the end of a train. Each
word adds 33 periods for `v = 1` and 34 periods for `v = 0`. Each period
lasts 15 ticks. The fixed monitor visits

```text
tick   18 + 1995j
site  −28 − 857j
ray    46 + 2852j
```

For positive `k`, sample when `133j ≥ 134k`. This is precisely the
condition that the launch has occurred. The monitor advances by four
713-ray words each time, while its clock spends 133 pulse periods. At
index `j` it has crossed `4(j−k)` words after launch and elapsed time
has consumed `133j−134k` periods. Thus the remaining train has

* `2k−j` periods for a high terminal bit, until zero at `j = 2k`.
* `3j−2k` periods for a low terminal bit, positive forever after launch.

A positive count is a literal high at the sampled cell. Zero is a literal
low. The Lean proof also verifies the remaining marker and pulse profile
at each strictly positive elapsed time up to that event.

For every odd `k`, start from state 0 and issue `k` zero commands. The
untouched run alternates states 0 and 3 and first misses at `2k`. In a
separate diagnostic, change just the **first** emitted bit at tick 14,
site −13, from 0 to 1. After arbitrarily many intervening rounds the
monitor stays high forever after launch. This tests causal influence
without using an edit in the construction.

## A smaller two-pin input

The first half of the replay also exercises a second layout. Its only
input pins encode `!p` and `!q` at rays 0 and 1. Rule 30 computes
`p && q` at tick 1, site −1. The adapter again launches a front.
Here the first `k` groups are PLUS, MINUS, PLUS, MINUS. PLUS reverses
the gains of MINUS, so each group contributes 134 pulses for either
marker. Pure MINUS follows. At tick `5+1995j`, site `−16−857j`,
all samples with `1 ≤ j < 2k` are high. For positive `k` the sample
at `2k` is low exactly on AND. Otherwise every positive sample stays
high. The balanced prefix, including its length, is fixed by the layout.

## Certificates

All the following modules are under [Rule30](../../../Rule30) with prefix
`BobbinRelayRailTwinStage`.

* `Five`, `FiveRun`, `FiveProgram`, `FiveMerge`, `FiveTotal` certify the
  register and its full transformations. `FiveEmit` and its continuations
  prove repeatedly generated adjacent bits and a feedback branch.
* `Race`, `RacePlusLow`, `RacePlusHigh`, `RaceMinusLow`, `RaceMinusHigh`
  certify the two words and their marker-dependent gains.
* `RaceRun`, `RaceRead`, `RacePhysical` and `RacePeriod` handle the balanced
  prefix and the direct two-pin experiment.
* `RaceFive`, `RacePlain`, `RaceStride`, `RaceStrideRead` and
  [RaceStridePhysical](../../../Rule30/BobbinRelayRailTwinStageRaceStridePhysical.lean)
  give the live source and its raw samples. See `Stride.firstLow`,
  `Stride.counter` and `Stride.observable`.
* `RaceLock` and `RaceLockRun` certify the initial periodic exterior via
  `Lock.sync`, `Lock.recover` and `Stride.literal`.

The next challenge is to use the count itself to decide a subsequent
operation on a still-live unbounded computation. The finite-state source
and the clocked test alone establish no universality claim.
