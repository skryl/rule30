# Moving a cyclic-tag head through growing registers

On the five-appendant Bobbin source, one update takes 32 sweeps at any
queue width. It consumes the current bit, appends a programmed word if
that bit is high, and promotes the first survivor to the next head.
All other survivors keep their logical values in physically larger
registers. Freshly generated bits can be tested on later updates of
the same run.

**The number of updates is still supplied at initialization.** The
field updates are exact and the finite compiler works. Running without
a supplied depth would require producing new control words on demand.
The last section gives the equations and a restriction on possible
solutions. This is a cyclic-tag source result. Mapping such a source
to Rule 30 with an intrinsic alarm requires separate proofs.

## One run

Start with the single high bit and three instructions, in order
`10`, `11`, `1`. The first instruction generates the next two bits.
The second reads a freshly written high. The third reads the other
freshly written bit, a low, and skips its append.

| Sweeps | Logical queue | Stored counts | Next action |
|---:|---|---|---|
| 0 | 1 | 5 | Append 10 |
| 32 | 10 | 5, 2 | Append 11 |
| 64 | 011 | 12, 5, 5 | Skip |
| 96 | 11 | 10, 10 | End of script |

[The replay](bobbin_logic_return_wings_rack.py) uses shared binary
substrings to execute all five original appendants without expanding
75,396,812,882,168,786 initial bits. It verifies the terminal queue in
537,296,374,291,630,790 source commands. The compiler sees the table,
the depth and the input width. It prepares both answers at each test.
The reference queue is computed after execution and supplies no control
signals.

## Physical layout in the source FIFO

The two [Wings](Wings.md) register forms are X(m) = A 1ᵐ B and
Y(n) = C 2ⁿ D. A gap is a word of high residues. A nonempty row with
four registers has the form

```text
X(m)   g₀   Y(n₁)   g₁   Y(n₂)   g₂   Y(n₃)   g₃
head        first        other        other
```

The number stored in a register encodes a zero if its remainder modulo
five is 2 and a one if its remainder is 0. Newly appended bits use
counts 2 and 5. The high digits may be arbitrarily large.

1. Six sweeps let the two kinds of [writers](../../../Rule30/BobbinLogicReturnWingsRack.lean)
   add three to every count. Their four fixed pieces regenerate. The
   seventh sweep converts the head's units to threes. The survivors'
   units remain twos.
2. The head now has residue 0 for a logical zero or 3 for a logical
   one. The next four sweeps select one of two payloads in **every**
   [gap](../../../Rule30/BobbinLogicReturnWingsRackPort.lean). Each
   selected payload contains the needed instructions for the remaining
   cleanup and the selected successor. The other disappears.
3. Twenty sweeps clear the old head and reshape every surviving field.
   The two sides of each stored count supply 2 or 5 additional twos.
   Thus each count n becomes n + 5 or n + 8. On the high branch a
   two-cell correction in the selected gap brings the latter to n + 10.
4. The final sweep uses write phase 0 on the first survivor, converting
   all its twos into ones for the new X. Phase 1 keeps the twos in
   every other Y. Gap material supplies the constants, selected new
   controls and fresh tail. With no survivors the tail starts directly
   in the proper form or the row empties.

The [array theorem](../../../Rule30/BobbinLogicReturnWingsRackArray.lean)
allows any number of growth periods and arbitrary outputs around every
retained count. The [conversion](../../../Rule30/BobbinLogicReturnWingsRackShift.lean)
and [one-step compiler](../../../Rule30/BobbinLogicReturnWingsRackCode.lean)
specialize it to one period. The [binary run theorem](../../../Rule30/BobbinLogicReturnWingsRackRun.lean)
tracks the actual register values and decoded queue through every
supplied update. If the simulated queue empties during this interval,
the binary source empties. No indefinite survival is inferred if the
script ends with data left.

## The missing controller

[Shift.Fits](../../../Rule30/BobbinLogicReturnWingsRackFits.lean)
tests a proposed row of gap words directly against its two possible
successors. It ignores how the compiler would have built them. At each
gap and on each branch it requires only the 32 exit phases and the
final output word. The first gap emits the new head prefix. Interior
gaps emit two neighboring register ends and the new gap between them.
The last gap adds the conditional tail.

[Shift.Orbit](../../../Rule30/BobbinLogicReturnWingsRackOrbit.lean)
requires a family of accepted codes at each date and width. Every
accepted code must satisfy these equations for two successors in the
family at the resulting widths. Given such a family and an initial
code, `Shift.halt` proves all-time exhaustion equivalence with the
chosen cyclic-tag program. The initial code is the only program input.

[Shift.distinguish](../../../Rule30/BobbinLogicReturnWingsRackDistinct.lean)
shows why a fixed repeating spacer is insufficient here. At sweep 31
the gap immediately after the first survivor must take phase 0 to 1.
A later interior gap must take 1 to 1. The same high word cannot do
both, since changing the entering phase translates the exit phase
equally. If two later interior gaps agree, following the low branch
forces their successors to agree one position closer to the head.
Repeating reaches the contradiction above.

The proof even compares different dates and widths. A row of width n
requires at least n − 2 distinct interior words under these equations.
The control material must therefore represent distance from the head,
or the layout or phase paths must change. There is also a restriction on how the last controller can grow.

There is a matching [suffix restriction](../../../Rule30/BobbinLogicReturnWingsRackSuffix.lean).
The exit phases uniquely determine the entering phases of a shared
suffix. Following the low branch therefore preserves a suffix relation
until one word reaches position zero. The last two required output
digits then contradict the final phase translation. This comparison
includes the first control as well as the later interior controls.

## Why a unary address fails at the tail

[Pieces.widthCap](../../../Rule30/BobbinLogicReturnWingsRackBound.lean)
gives a bound on width for any fixed number of periodic pieces in the
last controller, with a fixed upper bound on each period. It assumes
at least one nonempty appendant and the two-branch `Orbit` equations.
No restriction is placed on the other controllers. For example, a
terminal of the form `L U^i M V^j R` has five such pieces when
`L,U,M,V,R` are fixed. Neither exponent has to be bounded or even
computable from the width. The theorem still gives a uniform width
bound. A terminal with an increasing number of alternating blocks
or an increasing period remains possible.

The proof follows the physical order in which a gap produces its children.

1. [Interior words at different distances are prefix-free](../../../Rule30/BobbinLogicReturnWingsRackPrefix.lean).
   A shared prefix survives as a prefix under the same phase sequence.
   Each low branch moves the relevant gaps one step left. At the first
   promotion the first symbols of the required ends are 0 and 3.
   Translating the entering phase by one would turn 0 into 1.
2. On a positive append, the old terminal prints the controller just
   before the first new register, then the new registers and their
   controllers. That first controller identifies the old width. If
   two widths share an input prefix, the output of the shared part
   [must stop before completing this first controller](../../../Rule30/BobbinLogicReturnWingsRackRear.lean).
3. Of two first pieces with the same period word, the shorter is a
   prefix of the longer. The next terminal for the shorter piece must
   come entirely from the remaining pieces. Taking a suffix preserves
   the number of pieces. So does [running a fixed phase history](../../../Rule30/BobbinLogicReturnWingsRackPiece.lean),
   with a larger period bound. Over h sweeps, 5^h copies suffice to restore
   the phase sequence and each input letter has at most 2^h descendants.
4. False branches let us [wait until a nonempty appendant recurs](../../../Rule30/BobbinLogicReturnWingsRackWidth.lean).
   This costs at most one program period. [Induction on the number of pieces](../../../Rule30/BobbinLogicReturnWingsRackCap.lean)
   bounds all but at most one width per first period word. There are
   finitely many such words.

This rules out fixed lists of unary counters at the tail for unbounded
widths in this layout. It leaves open controllers with richer words,
different phase paths and constructions specialized to reachable branches.

```sh
lake build Rule30.BobbinLogicReturnWingsRackRun Rule30.BobbinLogicReturnWingsRackBound
python -m research.bobbin.logic_return.bobbin_logic_return_wings_rack 1 --program 10 11 1 --depth 3
python -m unittest tests.python.bobbin.test_bobbin_logic_return_wings_rack
```
