# Two overlapping Pitch transmissions

**One ordinary Rule 30 orbit emits two independently chosen bits before
either arrives.** The first later pin for each bit is exactly its
[Pitch](../../penta/pitch/README.md) affine destination. Each lamp controls its own
delivery. Invert either lamp in a separate run and only its lane changes.
The other delivery and every quiet pin retain their values.

[Shadow](../pitch_shadow/README.md) carries one pending bit alongside an
active carry. Duplex uses all four states for the two pending bits.
The later packets use a different code. This gives two live records,
with neither an additional independent carry nor a growing FIFO.
Universality remains open.

## Exact example

Let R = 2 and N = 2. Each slot spans D = 20R = 40 blocks. Put bit A
at site −1 and bit B at both 5 and 7. Every other initial cell agrees
for all four choices. The west is ultimately periodic and the initial
east from site 8 is arbitrary.

| Event | Block | Tick | Site | Reading |
|---|---:|---:|---:|---|
| First input | 0 | 0 | −1 | A |
| First lamp | 4 | 164 | −73 | A |
| Second input | 40 | 1560 | −721 | B |
| Second lamp | 49 | 1919 | −883 | B |
| Waiting slot 2 | 80 | 3120 | −1433 | NOT A |
| Same waiting slot | 80 | 3120 | −1437 | NOT B |
| First delivery | 240 | 9360 | −4321 | A |
| Second delivery | 2040 | 79560 | −36721 | B |

For a send at block k, the receipt is at block D(k+N). The sends
come from slots 0 and 1, at local offsets 4 and 9. Their receipts
are slots N+4 and N+D+9 respectively. Every other slot from 2
through the second delivery is quiet. The two diagnostic runs at
ticks 164 and 1919 give these pairs of received bits.

| Run | First receipt | Second receipt |
|---|---|---|
| Ordinary | A | B |
| Invert the first lamp only | NOT A | B |
| Invert the second lamp only | A | NOT B |

## What happens inside each slot

For all R ≥ 2, block k starts at tick 39k. Read the pin at site
−1−18k and the lamp at that site eight ticks later. The first D−5
blocks of each slot comprise five-block groups. Only the initial
pin of an active slot can be high. At local block indices congruent
to 4 modulo 5 the lamp equals that first pin. At indices congruent
to 2 the lamp is low. Both lamp columns stay dark in quiet slots.
Other lamp positions are outside the message.

A group returns the two bits to a common four-state packet. At the
start of a quiet slot read the inverted bits at 7−18k and 3−18k in
lane order. At later active slot boundaries the selected value is
at the pin and the other is at 4−18k. The final five blocks of the
preceding slot can exchange the two lanes and prepare either format.

Changing one issued lamp at any of the live sample times switches
the complete four-state packet within 31 more ticks. This changes
all subsequent reads of that lane, including both directions of a
bit flip. The claim concerns a change to the source lamp. Receipt
at the pin does not establish that the receiver uses that pin as
a fresh write port.

## Why a periodic calendar works

After the second delivery, the fixed controls repeat every 20 slots.
Lane A reads on residue N+4 and lane B on residue N+9 modulo 20.
Because D is divisible by 20, every later send at D·j+4 or D·j+9
reaches its own lane at slot k+N. This proves unboundedly many exact
address matches. Later messages are repetitions of two stored bits.
The setup cannot route an unbounded number of independent values.

* [The overlap theorem](../../../Rule30/DrumPitchDuplex.lean) identifies
  both readings, both deliveries and all four intervention outcomes.
* [The local intervention](../../../Rule30/DrumPitchDuplexFlip.lean) and
  [all later reads](../../../Rule30/DrumPitchDuplexTrial.lean) show how a
  single lamp change persists.
* [The periodic calendar](../../../Rule30/DrumPitchDuplexCalendar.lean)
  and [the address proof](../../../Rule30/DrumPitchDuplexAddress.lean)
  cover arbitrary R ≥ 2 and N ≥ 0.
* [General slot sampling](../../../Rule30/DrumPitchDuplexSample.lean)
  covers arbitrary preset activation and lane choices.

```sh
lake build Rule30.DrumPitchDuplex
make orbit_fast preload_fast
python -m research drum_pitch_duplex --pair 10
python -m unittest discover -s tests -p test_drum_pitch_duplex.py -v
```

The replay batches the western inverse by slot, then samples a single
orbit through the second arrival. It separately checks the two lamp
edits against every subsequent boundary packet. Add `--ordinary-only`
to skip the two edited runs. Tests include the full four-input table
when the fast binaries are present and a shorter Python reference.
