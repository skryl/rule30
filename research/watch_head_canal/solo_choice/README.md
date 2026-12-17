# A Track sample selects its own retry

One [eight-phase Track contact](../../track/singleton/README.md) now reaches the
[137-tick clock](../solo_armed/README.md) by either of two
routes. Every input misses the first chance. A low either sends on the
second chance or misses again and sends on the third. A high locks
the clock into permanent silence on the second chance. **No values
farther east can reverse the decision.**

[Selected.source and timing](../../../Rule30/WatchHeadCanalSoloChoiceResult.lean)
give the result on an actual Track installation. The input at the
selected command and every cell to its east are translated copies
of the original moving source. At the contact time only the 71 cells
immediately to its west and the plate farther west are prescribed.

The installation still needs a chosen command k in advance. The
retries consume one authenticated sample. They do not locate the
next tag command. We also have no theorem that *both* positive
timings occur among the canonical singleton contacts of the fixed
universal table. Both occur on ordinary Rule 30 inputs to this gate.

## How it works

Start with the [Steer](../../quick_library/steer/README.md) plate west of J ≥ 137.
At J put the low-order bit of `0x455f8f9322a9c7f2a`, followed by the
remaining 70 bits in increasing significance, including leading zeroes.
The sample b is at J+71. Read s from the next nine cells, starting with
its low bit at J+72.

The [same physical check](../solo_retry/README.md) is present
at J+5 on tick 55 in every branch. It is B followed by `000`, a miss.
Two other cells on this row control what happens next.

* J+43 is a regenerated copy of b. High inhibits all later requests.
* J+48 is high for a prompt retry. It is low exactly when b is low
  and s equals 50 modulo 64, 82 modulo 128, or 18 modulo 512.

[The table](../../../Rule30/WatchHeadCanalSoloChoiceData.lean) exhausts all 512
nine-bit words. Thirteen postpone a low request. There is no input
distribution assumption. A bit that is high at J+71 blocks every
one of the 512 possibilities and every infinite continuation.

| Input | Pins at tick 55 | J+5 at 55 | J+7 at 77 | J+9 at 99 | First break at J=137 |
|---|---|---|---|---|---|
| Low, prompt | 01 | B000 | B001 | Already sent | 645 |
| Low, delayed | 00 | B000 | B000 | B001 | 671 |
| High | 11 | B000 | Locked | Locked | Never |

B001 produces a westbound launch eleven ticks later.
[Alarm](../../../Rule30/WatchHeadCanalSoloChoiceAlarm.lean) proves the stated
checks, all-time silence or eventual disagreement at fixed site
zero. The final column reports raw measurements, in ticks relative
to the contact.

[Pin](../../../Rule30/WatchHeadCanalSoloChoicePin.lean) tests causality.
Changing only J+43 at tick 55 toggles the eventual alarm on every
branch. Setting only J+48 high on a delayed branch makes it send at
tick 77 instead. No edit is needed in an ordinary run.

## Scope of the fixed-source result

`Choice.Selected.family` in the namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo`
uses the fixed Track interpreter. For each input and spacing n,
the source halts iff **there exists k** whose installation alarms.
The detector checks site zero every tick. Picking k and preparing
the strip for its arrival remain outside Rule 30. The selected
installation preserves Track's probes and periodic exteriors by
`Edge.Selected.every` and `Edge.Selected.borders`.

## Reproduce

```sh
lake build Rule30.WatchHeadCanalSoloChoiceResult
make orbit_fast
python3 -m research watch_head_canal_solo_choice
python3 -m unittest discover -s tests -p 'test_watch_head_canal_solo_choice.py'
```

The executable starts at contact. It samples one unbroken light
cone per case. Tests exercise every s for each b, all 19 return
distances modulo the relay spacing, and the two one-cell edits.
