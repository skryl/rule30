# Four samples of a fixed column identify the start of a marked run

Read site **−8720**. Call the bit at time t `b(t)`. At every tick
with enough history, test these four readings.

| Age in ticks | Required bit | Role once aligned |
| ---: | :---: | --- |
| 298442 | 1 | State was low before the previous pair |
| 150014 | 1 | Previous operand was low |
| 793 | 0 | Current operand is high |
| 0 | 0 | Current result is high |

These are four individual bits, including the current one. The
history spans **298,443 ticks**. This is a fixed external temporal
test. Rule 30 produces the bits. It has no extra cell computing
their conjunction in this construction.

On any operand stream starting with a high and initial state low,
this reports exactly the **first** mark of every consecutive run of
marks. A single leading high can always be prepended to a literal
word. It preserves the low starting state for the rest of the word.
[Ping.general](../../../Rule30/CompassBellCrestTempoFieldCarryPingOnset.lean)
proves existence of a report iff the [32-slot Chime program](../field_carry_chime/README.md)
reaches a marked command on the original word. This is the
Choral installation with its full infinite continuation.

On the [Peal code](../field_carry_peal/README.md), accept the above
test **or** the same test with the first two ages increased by
149,221. The two tests share the last two readings. These **six**
samples report every individual mark, including adjacent ones, on
the full orbit. Each report comes 613 ticks after the corresponding
second physical Queue contact. The six ages span 447,664 ticks.

The [fixed-exterior theorem](../../../Rule30/CompassBellCrestTempoFieldCarryPingFixed.lean)
uses one encoding for every input width. Four readings suffice
for the first mark, with silence forever if there is none. Six
preserve every mark through any chosen extra margin. After that
margin on a positive input the exact history is unspecified.

## How a reader finds the phase

A turn takes P = 149,221 ticks. The [Echo proof](../field_carry_echo/README.md)
shows that the only samples that can change between any two turns
are in the interval 7830–8603 or at 9228, 9230 and 9232.
Even within the interval the values at 8437 and 8439 are fixed.
The [alignment proof](../../../Rule30/CompassBellCrestTempoFieldCarryPing.lean)
uses these two exceptions.

1. The older high and the current low imply that the sample at
   t changed between two turns. The other high and low show
   another change at t−793.
2. The first interval is too short to contain both changes.
   No pair straddles a turn boundary. The only candidates are
   (8435, 9228), (8437, 9230) and (8439, 9232). The latter two
   require a change at a fixed bit.
3. At 8435 the cell shows the complement of the fresh operand.
   At 9228 it shows the complement of the XNOR result returned by
   the physical pair. Low at both means both operands were high.
   The earlier pair of highs confirms a low state followed by a
   low input. That was the transition into the high state.

In the Peal code there are at most two consecutive high operands.
The second test looks back one extra turn for that same transition.
[Ping.receive](../../../Rule30/CompassBellCrestTempoFieldCarryPingRead.lean)
proves that no marked case can escape both tests. The reader
never divides time by P. It only delays and compares bits.

The scope is ordinary, uninterrupted evolutions. A diagnostic edit
to a physical head can come *after* the operand sample at 8435.
Use [Echo](../field_carry_echo/README.md) for its guarantees on edited
trajectories. This result reduces the number of samples in the
reader. It leaves general cyclic tag halting open.

## Replay

The [packed replay](compass_bell_crest_tempo_field_carry_ping.py)
samples every tick of one column from one ordinary Rule 30 orbit.
The test accepts only the bit string. A separate source run checks
its output. On word `1`, commands 761 and 793 are marked.
The four-sample test reports at tick 755333. The six-sample test
reports there and at 904554. Word `0` stays silent.

```sh
make orbit_fast preload_fast
python3 -m research compass_bell_crest_tempo_field_carry_ping 1
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_ping.py
lake build Rule30.CompassBellCrestTempoFieldCarryPingFixed
```
