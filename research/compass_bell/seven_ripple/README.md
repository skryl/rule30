# A single generated bit controls every later operation

In a [Twist](../seven_twist/README.md) installation, take any
identity instruction I. Its incoming state b can have been computed
by any prefix of earlier commands. At the start of this instruction
the two table cells say 01 and the incoming state is visible three
sites beyond the end of the word.

**28 ticks later a different cell holds b.** Changing that cell alone
on a copy reverses the next state. Both copies continue to execute
the entire remaining program at the same physical times. Identities
preserve the difference, X reverses both states, and a set or reset
erases it.

The unmodified run is ordinary Rule 30. The changed run is a
diagnostic counterfactual. No detector or source guard uses the
state value to schedule the change.

## One difference

Let m be the word length, R = 336(m+1) and N = R+5m.
Choose any index i with command I, counting from zero. Put
j = 15(N−5i).

| Tick | Site | Unmodified | Diagnostic copy |
|---:|---:|---|---|
| 56+280i | j+3 | b | b |
| 84+280i | j−1 | b | b before the flip |
| 336+280i | j−72 | b | 1−b |

The last row is the incoming state position of the next instruction,
or the final state position. The installed identity word has column
28 equal to zero at both launches regardless of b. At tick 84+280i
the same position now depends on b.

The fixed 01 detector examines sites 0 and 1 on every tick from
startup. Apply the common output selector to the state remaining
after the last command in each copy. A one gives the first report
at 56+280m+70R+20. A zero gives permanent silence. For example,
with the identity output selector, 0IX reports and 1IX stays
silent. Changing the indicated cell at the I instruction exchanges
those outcomes.

The [cyclic tag scanner](../seven_anchor/README.md) reaches
an active one in phase 27 when b = 0 or phase 42 when b = 1.
This happens after the original tape is gone and before any mark.
On the diagnostic copy replace that step's appendant by the other
phase's appendant. The head still advances and the clock still
moves one phase. This one replacement gives precisely the changed
report criterion. Every negative copy remains live forever.

## Repeated probes on a copy

Write `*` for an I whose generated cell is changed. A plain I probes
the same bit and leaves it untouched. For example, `IIII`, `*I*I`
and `***I` all use exactly the same installed row and source tape.

| Diagnostic choices | Initial and successive states | First report |
|---|---|---|
| `IIII` | 00000 | none |
| `*I*I` | 01100 | none |
| `***I` | 01011 | 118796 |
| `****` | 01010 | none |

The choice list is supplied externally. Each changed bit affects
what the next probe finds. With only I and `*` the result is the
parity of the changes. Arbitrary ordinary commands can be interleaved
with probes. The same transcript gives the actual generated source
instructions, interrupted only by the designated diagnostic appendant
replacements.

This still uses a finite encoded sequence of identity words. The
[alternating western tail](../../project/proof_plan/README.md) also gives an effective
time bound on the unmodified stationary detector. The result
establishes repeated causal use of selected physical bits. General
cyclic tag simulation and a self-sustaining instruction supply remain
open.

## Proof and replay

`Ripple.checked` verifies all continuations at the altered bit.
The proof takes the entire set of possible prefixes at tick 28,
checks that cell b, reverses it and verifies regeneration of the
opposite state. Separation from the packet of future commands lets
the altered front meet every subsequent word. `Ripple.joint` and
`Ripple.opposite` cover the single change and both suffix traces.
`Ripple.paired` covers an arbitrary list and the corresponding
source transcript. `Ripple.parity` identifies the common installation
and parity specialization.

```sh
python -m research compass_bell_aperture_seven_ripple 0IX
python -m research compass_bell_aperture_seven_ripple '0*X'
python -m research compass_bell_aperture_seven_ripple '****'
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_ripple.py'
```

The replay tests an exact finite cone through all indicated copies
and a bounded number of later ticks. Its phase numbers are computed
from physical samples. The source correspondence and permanent
negative conclusions use the Lean proofs in
`CompassBellApertureSevenRippleControl.lean`.
