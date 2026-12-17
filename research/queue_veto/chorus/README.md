# Storing one generated Penta report in Vane

A selected moving queue sample now drives a stationary, recurring Rule 30
memory. For the fixed five-appendant [Pulse source](../../../Rule30/PentaPulse.lean)
any positive sample comes from a generated command after the initial tape
has been consumed. The same western adapter works for all programs and
inputs at a chosen slot and retry. Flipping only that moving physical cell
reverses the stored value and every subsequent alarm decision.

**Each slot still needs a separate installation.** A positive report is
stored indefinitely. The receiver has no provision yet for accepting
later commands after a negative read. [Chorus](../../penta/chorus/README.md) still
chooses a private appointment from earlier observer data. Its numeric
value alone reveals the bit if the scale and command index are known.

## One orbit from the chosen command to the latch

Let `T` be that private appointment. The public budget `H ≥ T` depends on
the slot and retry. Move Chorus 279 sites east. The raw bit is at site
`A + 279` where `A = 15 + 143(H+1) − floor(T/2)`. The public deadline is
`D = 28 + 286(H+1)`. Between slot selection and readout, only Rule 30
acts. No stage reloads the row.

| Tick | Physical observation | High source | Low source |
| --- | --- | --- | --- |
| `T` | Moving sample at `A + 279` | 1 | 0 |
| `D − 11` | Site 281 | 1 | 1 |
| `D` | Site 281 | 0 | 1 |
| `D + 1` | Sites 276 through 280 | 01101 | 01100 |
| `D + 831` | [Octet](../../../Rule30/TrackChimeOctet.lean) return at site 0 | Label 3 | Label 13 |
| `D + 2,100,092 + 2,097,152 k` | [Vane](../../track_chime/vane/README.md) test at site −884 | Pass | Fail |

The [adapter](../../../Rule30/QueueVetoChorusDock.lean) keeps the translated source
from site `281 − D` eastward. West of that cut, invert the desired western
face using only the earlier periodic Flare values at the two bordering
rays. This preserves the eastern half-line starting at `281 − D + u` at
every tick `u`. In particular the [earlier hand registers and taps](../../../Rule30/QueueVetoChorusSource.lean)
still give the same command history as the corresponding Penta board.
All sites through 281 have identical histories across all inputs strictly
before `D`. The western exterior is ultimately periodic, common at this
slot and retry, and the east is ultimately zero.

At tick `D`, sites 279 and 280 hold `10`. One Rule 30 step complements the
live bit into site 280. The [other four cells and the face](../../../Rule30/QueueVetoChorusAct.lean)
are fixed independently of the east. [Changing the single real moving
sample](../../../Rule30/QueueVetoChorusRaw.lean) at `T` reverses the entire later
alarm classification. This change is a diagnostic experiment only.

## Exact finite observation

The [detector](../../../Rule30/QueueVetoChorusRead.lean) requires a high and a low
eleven ticks apart at 281, followed 2,100,092 ticks after the low by the
fixed sparse or dense vertical test at −884. It takes no timing input.
The first pair cannot finish before `D` because that column still has
period eleven. Starting at `D + 2,100,092` the test passes **only** on
the displayed positive progression for nonnegative integer `k`, excluding
any spurious later match on negatives.

[QueueVetoChorusResult](../../../Rule30/QueueVetoChorusResult.lean) proves that
some installation reports exactly when the encoded two-counter machine
terminates. In that case every sufficiently late installation reports,
so any cofinal set of tested slots suffices. A nonterminating machine
has no match at any time on any of these rows. Exchanging the order of
the quantifiers to give a single autonomous row for all slots remains
open.

## Independent finite replay

```sh
lake build Rule30.QueueVetoChorusResult
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_queue_veto_chorus.py
python3 -m research queue_veto_chorus --tapes
python3 -m research queue_veto_chorus --full
```

The quick tests cover ordinary and one-cell diagnostic runs through the
returned label. The tapes option uses two actual command-zero Penta
openings with a common public deadline of 952,408. The full option
follows a short synthetic Pin contact and its single-cell diagnostic
through the sparse Vane test. These are finite light cones. The general
generated-command and infinite-time statements are proved in Lean.
