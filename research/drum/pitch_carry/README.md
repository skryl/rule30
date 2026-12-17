# Pitch with an active carry and one-slot feedback

One unedited Rule 30 orbit updates a two-bit register indefinitely.
The carry `q` chooses which of two lamp columns can light. The input
pin `b` enables that lamp and can toggle the carry. A fixed western
tape chooses a column `r` to feed into the next pin and a toggle
control `t` for each slot. The same tape works for all four initial
pairs. An eventually periodic choice of controls gives an ultimately
periodic western background. All sites east of site 7 start arbitrarily.

```text
next carry = q XOR (b AND t)
next pin   = b AND (q = r)
```

The earlier [phase-zero circuit](../pitch/README.md) held the carry low.
Here each slot implements the two active [Pitch](../../penta/pitch/README.md)
emission columns and the full carry update. The next pin always
comes from the immediately preceding slot. A delayed queue with
independently routed children, a fixed-site halt alarm and Rule 30
universality remain open.

## Reading the cells

Block k starts at tick 39k. The pin is at site −1−18k and its lamp
is that very site eight ticks later. The eight-cell packet begins
at −18k. At the initial boundary the two carry packets are 78 and
238 in low-bit-first order. Changing q flips precisely sites 5 and
7 together. Changing b flips precisely site −1.

For every size R ≥ 2, each slot has D = 20R blocks. For the first
D−5 blocks the physical circuit obeys the Tern pin, lamp and packet
laws. Only the first block takes a possibly high input. The table
shows the two sampled columns at local offsets h modulo 5 and the
stored packet phase after the first 15R blocks.

| q | b | Lamp at h ≡ 4 | Lamp at h ≡ 2 | Stored phase | Next q with t = 1 |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 0 | 1 | 1 | 0 | 2 | 1 |
| 1 | 0 | 0 | 0 | 1 | 1 |
| 1 | 1 | 0 | 1 | 3 | 0 |

Selector r = 0 picks column 4 and r = 1 picks column 2. With t = 0
the next carry is q. All copies of a selected column in one slot
represent the same bit. The other columns have no assigned message.

## How a lamp drives the next pin

The protected register begins 12 sites west of the packet and covers
20 cells. At slot entry its low-bit-first integer is
`1097 + 2048*b + 4096*packet[q]`. Three shielded 13-tick turns of
command 153202 implement each ordinary block. The final five blocks
consume one of four 15-command sequences. This restores the 20-cell
register with the updated packet and the selected pin. The tape
depends only on the size and the control policy.

An independent diagnostic tests physical dependence. Pick any high
in the selected column and invert only that lamp at its sample tick.
The register takes the other branch by the next block boundary. The
next pin and every subsequent pin become low under any continuation
of the tape. The reverse intervention also works from the paired low
states, (q,b) = (1,0) for r = 0 and (0,1) for r = 1. In that case
the next pin becomes high. These extra runs are separate from the
ordinary recurrence.

## A travelling oscillator

Set t = 1 and alternate r = 0, 1, 0, 1, … . Only the initial pair
(0,1) keeps the pin high forever. The carry toggles every slot,
and the emitting column switches with it. From all other initial
pairs every pin after the first slot is low.

For R = 2 the first high is sampled at site −73 at tick 164.
It feeds the next pin at site −721 at tick 1560. The second slot
samples the other column at site −757 at tick 1646 and feeds the
pin at site −1441 at tick 3120. The sites keep moving west.

## Check the result

* [Register words and exits](../../../Rule30/DrumPitchCarryCode.lean) and
  [local bounds](../../../Rule30/DrumPitchCarryTable.lean) certify all
  16 combinations of q, b, r, t.
* [Ordinary blocks](../../../Rule30/DrumPitchCarryBlock.lean) and
  [the slot](../../../Rule30/DrumPitchCarrySlot.lean) prove the active
  instruction and register transitions.
* [Infinite recurrence](../../../Rule30/DrumPitchCarryLive.lean),
  [position and periodicity](../../../Rule30/DrumPitchCarryCoordinates.lean)
  and [the feedback law](../../../Rule30/DrumPitchCarryRun.lean) identify
  the cells on one orbit.
* [The trial](../../../Rule30/DrumPitchCarryTrial.lean) follows a single
  changed lamp. [The Pitch theorem](../../../Rule30/DrumPitchCarryTag.lean)
  checks every scheduled child offset for both carry phases.
  The scheduling condition identifies samples externally. It does
  not deliver the children to their individual destinations.
* [The oscillator](../../../Rule30/DrumPitchCarry.lean) proves the infinite
  active trace, the inactive cases and the exact input sites.

```sh
lake build Rule30.DrumPitchCarry
make orbit_fast
python -m research drum_pitch_carry --size 2 --slots 4
python -m unittest discover -s tests -p test_drum_pitch_carry.py -v
```

The finite replay checks 160 blocks, all 480 control words and
28 separate one-cell interventions. Add `--ordinary-only` to run
only the original orbit. The Lean proof uses an infinite tape.
