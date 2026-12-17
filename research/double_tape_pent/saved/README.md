# Both outputs of a full adder return as operands

[Adder.arithmetic](../../../Rule30/DoubleTapePentSavedFeedback.lean) follows a
single Rule 30 trajectory through arbitrarily many rounds. Two raw sites
hold the operands a and b. The station adds a + b + d with a one-bit
literal d, writes the sum bit s and the carry bit c, then uses those two
bits as the next operands. A second pin h selects the polarity of the
carry. In formulas,

    s + 2c = a + b + d
    (a', b') = (s, c XOR h)

All site numbers below are absolute. The tick is relative to 8245 times
the round number. The same sites work for all four choices of the pins.

| Tick | Sites | Contents |
| ---: | ---: | --- |
| 559 | −258, −253 | a, b |
| 637 | −297 | NOT d |
| 639 | −295 | NOT s |
| 767 | −354, −349 | c, s |
| 780 | −363 | h |
| 782 | −361 | c XOR h |
| 910 | −420, −415 | s, c XOR h |
| 8245 | station | ready for another operation |

The two pin values occupy just the high bits of two 19-bit commands
with indices 8 and 19, numbered from zero. The remaining 31 commands are
fixed. The common lower tape is computed from the instructions without
running the adder. Choosing an initial pair changes only the station
header. A change to a later command can require multiple initial edits
because the lower tape is compiled by inversion.

## Feedback with constant pins

[Adder.autonomous](../../../Rule30/DoubleTapePentSavedFeedback.lean) constructs
a single finite encoding with ultimately periodic exterior. Holding d=0
and h=1 gives the infinite sequence

    (0,0) → (0,1) → (1,1) → (0,0) → …

Both live bits keep changing. No operation number or computed answer
is supplied to the two pins. The encoding proof uses the general
[periodic compiler](../../../Rule30/DoubleTapePentPeriod.lean), with its large
exponential bound. The Python replay runs finite prefixes with a
terminal detector. For three rounds the only hit is tick 31301.

The normal return and the two write interventions share a proof.
Flip either or both of the two individual sites at ticks 639 and 782.
A change at 639 changes the new low operand without disturbing the
actual carry at 767. A change at 782 changes the new high operand.
[Adder.reuse and Adder.target](../../../Rule30/DoubleTapePentSavedFeedback.lean)
allow such edits on every round. Any desired pair can thereby be forced
at the next input. These interventions are external tests of causation.
The autonomous theorem uses no interventions.

## Reversible two-bit arithmetic on the same rails

A [second instruction family](../../../Rule30/TwoFiveSaveCounter.lean) writes
w = a XOR d and updates b by XOR with h and an optional trigger w or
NOT w. With d=1, h=0 these two trigger choices give decrement and
increment modulo four. Its two raw writes are at tick 574, site −265
and tick 717, site −331. Both enter the next operation on the same input
sites as above after a 7880-tick return.
[Active.separate](../../../Rule30/DoubleTapePentSavedRun.lean) proves that all
four choices of intervention on one pair remain distinct on **every**
later read and write under any sequence of these reversible operations.
In contrast, full addition can merge the two inputs (0,1) and (1,0).

[Two packet gates](../../../Rule30/TwoFiveSave.lean) underlie the constructions.
The [ordinary full adder](../../../Rule30/TwoFiveSaveAdd.lean) also retains sum
and carry from two literal inputs and one incoming live bit in 221 ticks.
The [feedback version](../../../Rule30/TwoFiveSaveFold.lean) routes the stored
pair directly into the adder and includes the second editable write.
The fixed [station](../../../Rule30/DoubleTapePentSavedFold.lean) consumes 33
commands per feedback round. The finite terminal readout theorem
`Adder.pulse` fires exactly at 8245n + 6566 if the final pair is zero,
and never otherwise. The reversible family has the analogous theorem
`Saved.pulse` with 7880n + 6566. These readout theorems concern unedited
programs. The Python test also checks finite mixtures of both families.

The register holds two bits total. Repeated use of those bits does
not supply storage for two unbounded counters.

```sh
lake build Rule30.DoubleTapePentSavedFeedback
python3 -m research double_tape_pent_saved
python3 -m unittest discover -s tests -p 'test_double_tape_pent_saved.py'
```
