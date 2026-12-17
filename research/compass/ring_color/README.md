# The computational power of Ring record colours

The [record observer](../ring_peak/README.md) keeps a colour from the
13-phase display whenever the lower blank run sets a record. Suppose
a deterministic finite-state receiver gets the complete sequence of
these colours, including every intermediate record and the infinite
continuation after the end symbol.

**Such a receiver can ever signal on exactly the regular languages of
the initial binary tape.** This result concerns a yes-or-no event at
some time. It places no bound on how long the receiver may wait. The
receiver in this theorem sees neither the numerical record depths nor
the gaps between arrivals.

Consequently a phase table with a regular marked language can use this
channel. The [pilot](../pilot/README.md) is one example. A program whose
marked language is nonregular needs more information or a more powerful
receiver. The theorem leaves the Rule 30 orbit and both encodings intact.

## The complete record sequence

At slot $j$ put $d=16^j\bmod 13$. The values of $d$ cycle through 1,
3 and 9. Multiply every entry of the following table by $d$ modulo
13 and concatenate the blocks, advancing the slot once per input bit.

| Current bit | Following bit | Record colours before the next slot |
|---|---|---|
| 0 | Any or end | 8, 9 |
| 1 | 0 | 10 |
| 1 | 1 | 10, 11, 0 |
| 1 | End | 10, 11 |

The empty suffix contributes $0,d$. The rest begins with $3d$, then
doubles modulo 13 forever. In particular a one followed by zero has
a single-colour block. Its first pair in the record decoder incorporates
the next slot's first colour.

For an $n$-state receiver with a separate absorbing alarm, a tape
automaton can retain the receiver state or alarm, one of three slots
and one pending bit or no bit. This takes at most $9(n+1)$ states.
At end of input it flushes the pending bit and processes the two
empty-suffix colours. Checking the next $13(n+1)$ transitions suffices.
The pair consisting of colour and state has only that many possibilities.

In the other direction a tape automaton with $n$ states needs at most
$14n+1$ receiver states besides the alarm. Save the tape state and either
one of 13 colours or the initial absence of a colour. Process each new
pair by the record decoder. Accept or enter a permanent reject state at
the end symbol.

## Proof and replay

[Color](../../../Rule30/CompassRingColor.lean) identifies the physical record
process with successive additions of the lowest set bit.
[Block](../../../Rule30/CompassRingColorBlock.lean) verifies the one-bit delay
and [Tail](../../../Rule30/CompassRingColorTail.lean) gives the finite bound for
all later signals. [Upper](../../../Rule30/CompassRingColorUpper.lean) implements
the tape automaton. [Lower](../../../Rule30/CompassRingColorLower.lean) implements
the reverse compilation and proves `Color.classification`.

Run `python3 -m unittest discover -s tests -p test_compass_ring_color.py`.
The tests compare the complete colour blocks through nine-bit inputs
against the record clock and check the compiled scan on 405 two-state
receivers. A separate case places the first alarm well past the end.
