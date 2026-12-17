# A generated Siren flag and a stationary oscillator

On a fixed growing cyclic tag program, the [Siren](../../compass/siren/README.md)
compiler writes the reserved word 0110 at a marked read. No adjacent
ones occur on the compiled input. The first such pair at the front
has a corresponding raw 0110 on four consecutive ticks and sites of
a single unedited Rule 30 run. One tick after the last bit, site 24
breaks its period-14 rhythm for the first time.

The receiver checks **every tick**, including startup, writes and
the gaps between commands. It compares the current bit on site 24
with that site's bit fourteen ticks ago, starting at tick 14. There
is no first loss on a negative input. The literal four-bit detector
also stays silent forever in that case.

This is a separate installation for a restricted source. The input
language is regular. The positive condition reduces to at least one
literal one. The encoder never searches for the first one. The proof
relates actual compiled head pairs to the physical tests, without
implementing the entire compiled queue on the receiver. In particular
the [general Queue](../../compass_queue/overview/README.md) marker still needs a physical
connection to such a receiver.

## Growing source and compiler

Start with a leading zero followed by the input w. Replace each bit b
by six zeros, its complement and b. Define the negative and positive
commands as 01100000 and 01101100. An eight-phase cyclic tag program
has these nonempty appendants on a high head.

| Phase | Output |
| ---: | --- |
| 2 | Two negative commands |
| 6 | One negative command |
| 7 | One positive command |

Mark phase 5. The writer pass cannot trigger that mark. It produces
one new command per bit, in order. Each command then produces two
negative commands. The original source tape at turn j has length

```
L = 8 (length(w) + 1 + j).
```

Its pop count is also L. Turn 0 is the leading negative. Turn j
between 1 and the input length tests literal j, counting from one.
Later tests are negative indefinitely. If the first high occurs at
turn j, its first marked pop has index L+5. That one was generated
by the phase-7 appendant.

Apply the ordinary Siren compiler to this source. The compiled
input and every preceding tape are free of 11. The first append
of 0110 has completed after 4(L+5)+1 compiled pops. The original
queue just before the marked read has length L+11. Hence the
first 11 reaches the compiled front after

```
4 ((L+5) + (L+11)) + 1 = 8L+65
```

pops. [Arrival](../../../Rule30/CompassBellCrestTempoFieldCarryClaveArrival.lean)
and [Front](../../../Rule30/CompassBellCrestTempoFieldCarryClaveFront.lean)
prove this first-return formula for **any** Siren source, replacing
L+5 and L+11 by the actual index and live queue length. Subsequent
appends go behind the flag. Siren's renewal theorem supplies
arbitrarily long trains of flags on the compiled tape.

## One literal change per high input bit

The ordinary input uses the [Mast](../../hidden_tile/mast/README.md) western
wall at phase 4, and the low-site-first seed 0x1d0ce6bf at sites
0 through 31. The east is blank. For each one at literal j, toggle
the initial cell at −10−14j. The first possible sites are −24,
−38 and −52. The exterior is fixed with period 728. The finite
patch has at most 14 length(w)+770 cells.

No times, flags or post-launch edits are supplied. The first
difference from the undisturbed clock travels east at one site
per tick by left permutativity. At every turn through the first
positive, the physical tests recover three pairs of adjacent
heads of the compiled run. Let T = 14j+10.

| Compiled pop | Launch tick | Pair |
| ---: | ---: | --- |
| 8L+35 | 14j | 01 |
| 8L+40 | 14j+5 | 10 |
| 8L+65 | T | 00 or 11 |

The three launches can be identified by the words 11111, 00101
and 10001 on sites 2, 3, 4, 5 and 7 respectively. Take the
complement of site 0 as the first bit. If it is high, read site 1
one tick later. Otherwise read site 1 three ticks later. On a
positive test the first local lag loss on site 2 occurs at T+2.

In fact the compiled four bits starting at pop 8L+64 are 0000 or
the genuine appended 0110. The two decoys are adjacent reads in
the preceding ordinary command. This is proved by following the
surviving prefix of the compiled queue, including the negative case
where no flag was appended.

## Reading the four raw cells

Probe sites 20, 21, 22 and 23 at successive ticks starting at T+20.
These raw bits are 1001 on a miss and 0110 on a hit. On every
undisturbed clock phase the four-bit diagonal differs from 0110.
Each earlier diagonal ends ahead of the first difference, so no
other start tick can give an earlier flag.

At T+24 the actual bit on site 24 is the complement of the final
bit just read on site 23. Its lagged value is zero. All earlier
comparisons agree. Thus each first raw 0110 has a first loss on
this stationary oscillator exactly four ticks after the start of
the word. The proof makes no predictions about later losses after
the first hit.

A separate control trial inverts the first raw marker bit at
site 20 before reading it. This reverses **all four raw bits**,
switches the loss result at T+24 and preserves every earlier lag
comparison. Both the marker and the oscillator carry the same
leading difference. No independent four-input logic gate is
claimed.

## Continuing after suppressed tests

A second encoding installs the same literal stream at the first
tap by finite reverse evolution. It uses the same exteriors and
728 (length(w)+2)+32 cells. It supplies no second-tap history.
The forward orbit generates that bit, the flag and the loss.

On a true test, change site 0 immediately after the first reading,
or site 1 immediately after the second reading. Either edit cancels
this candidate. Both edits together restore the original outcome.
When a candidate is canceled the guarded installation recovers
the correct state for the next test. This holds for any number of
canceled candidates on one input. If all are canceled, no raw
0110 or lag loss occurs at any date. These edits are separate
diagnostics. Neither ordinary encoding uses them.

## Replay

For 001, the first flag is written after 245 compiled pops, and
the first 11 reaches the front after 513 pops. The first physical
site-2 loss is at tick 54. The raw 0110 starts at tick 72.
The first site-24 loss is at tick 76.

```sh
lake build Rule30.CompassBellCrestTempoFieldCarryClaveSiren
python3 -m unittest discover -s tests -p 'test_compass_bell_crest_tempo_field_carry_clave.py'
python3 -m research compass_bell_crest_tempo_field_carry_clave 001
python3 -m research compass_bell_crest_tempo_field_carry_clave 001 --invert 3
python3 -m research compass_bell_crest_tempo_field_carry_clave 001101 --guarded --first 3 --second 4
```

The Python replay runs the two tag programs independently by deque
and samples an exact Rule 30 cone. Tests cover both encodings on
all 63 words through length five. With the fast sampler they also
cover a first high after 4096 zeros, a long productive negative
and 255 consecutive muted positives followed by a real hit.

[Compile](../../../Rule30/CompassBellCrestTempoFieldCarryClaveCompile.lean),
[Window](../../../Rule30/CompassBellCrestTempoFieldCarryClaveWindow.lean)
and [Siren](../../../Rule30/CompassBellCrestTempoFieldCarryClaveSiren.lean)
connect the compiler and the physical observations.
[Wire](../../../Rule30/CompassBellCrestTempoFieldCarryClaveWire.lean),
[Diagonal](../../../Rule30/CompassBellCrestTempoFieldCarryClaveDiagonal.lean),
[Receiver](../../../Rule30/CompassBellCrestTempoFieldCarryClaveReceiver.lean)
and [Station](../../../Rule30/CompassBellCrestTempoFieldCarryClaveStation.lean)
prove propagation and continuous detection.
[Intervene](../../../Rule30/CompassBellCrestTempoFieldCarryClaveIntervene.lean)
and [Edit](../../../Rule30/CompassBellCrestTempoFieldCarryClaveEdit.lean)
certify the separate control trials.
