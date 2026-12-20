# Division by two, a half-adder and a third digit on one Rule 30 orbit

The input is one pulse with an unbounded delay of `34k` ticks. A fixed
164-cell section converts it to a pulse that carries **the quotient in
its arrival time and the remainder in one cell**. Five more cells use that
generated bit and the next bit of the quotient together. Seven further
cells use a third digit. All three sections operate on the same ordinary
Rule 30 run.

This is a finite chain. Its final pulse still carries the unbounded
quotient. Recovering that quotient numerically from the date takes an
external observer. There is no all-time physical halt signal or proof of
indefinite continuation for this arithmetic chain.

## The moving ports

The coordinate `r` at tick `t` means physical site `r+t`. A pulse begins
when two cells at a port first depart from the expected idle sequence.
Only the first cell and the OR of the two affect sites to their west in
this moving frame. The certificates check this effective pair throughout
the wait and prove a specific contiguous block of raw cells upon arrival.

Let `d, e, f` be the first three binary digits of k, least significant
first. With the input port at zero, the first pulse has a fixed
[49-cell code](../../../Rule30/LampStopOctaveHalf.lean) and starts at
tick `34k`. The arrivals are as follows.

| Port | Idle period | First departure |
|---|---:|---|
| −164 | 68 | T = 146 + 68⌊k/2⌋ |
| −169 | 136 | T + 4 if e = 0, T + 9 + d otherwise |
| −176 | 272 | 272⌊k/8⌋ plus the offset below |

| k mod 8 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Offset | 158 | 158 | 232 | 232 | 292 | 292 | 363 | 367 |
| Certified width | 9 | 13 | 4 | 4 | 11 | 15 | 8 | 6 |
| Packed word | 138 | 446 | 10 | 8 | 439 | 9719 | 107 | 36 |

Each packed word stores the westernmost cell as its low bit. The date and
at most seven cells of the [third pulse](../../../Rule30/LampStopOctaveHalfTriad.lean)
distinguish any two delays, even when the pulse widths differ.
This follows from `Triad.unique` in the
[arithmetic proof](../../../Rule30/LampStopOctaveHalfTriadArithmetic.lean).

## Exactly which generated bit is used?

The [first pulse out](../../../Rule30/LampStopOctaveHalf.lean) is the
14-bit word `0x2690 + 256d`. Its only variable cell is physical site
`T−156`. Forcing that one cell on a separate copy replaces the remainder
throughout the [next pulse and arithmetic](../../../Rule30/LampStopOctaveHalfGateEdit.lean).
The normal run requires no edits.

At T + 10 the following cells coexist in the moving frame. The second
section also has a [one-cell selector](../../../Rule30/LampStopOctaveHalfGate.lean)
that can replace e by its complement. The third section is proved for
the ordinary selector shown here.

| Moving coordinate | Bit |
|---|---|
| −176 | f |
| −170 | d |
| −169 | Complement of the half-adder carry, ¬(d ∧ e) |
| −167 | e |
| −166 | Half-adder sum, d XOR e |

At T + 13 the cell at −176 is ¬(d ∧ e ∧ f). At T + 14 the cell at −174 is
one if at least two digits are one. Flipping just the generated
complemented carry on a diagnostic copy changes this latter function
to `f AND (d OR NOT e)`. The proof uses an open eastern tail after
the specified pulse and allows any initial continuation west of −176.

## A weighted source and a replay

The [weighted bank](../../../Rule30/LampStopOctaveHalfPace.lean) drives
the chain from a single finite row on blank stock. A false slot contributes
its weight to the delay value V. A true slot contributes zero. The
source's actual k equals `8B+V`, where B depends only on the weights
and layout. Neutral padding aligns the origin of all three clocks,
so the data can change without recompiling the receiver or rephasing
the output. The decimal value of V can be arbitrarily large.

The command line accepts a binary word with its low digit first.
Build `orbit_fast` and run from the repository root.

```sh
python -m research.general.lamp_stop.octave_half_replay 110
python -m research.general.lamp_stop.octave_half_replay 110 --flip carry
python -m unittest discover -s tests/python/general -p test_lamp_stop_half.py
```

The first example represents V = 3. On the AVX-512 replay the input
pulse arrived at tick 265846, then the three ports fired at 265958,
265968 and 265976. The digits were 1, 1, 0 and the majority was one.
The second run flipped the complemented carry after reading the pins
at tick 265968. The majority became zero. The replay reports a raw
15-cell sample at the last departure. Only the width in the table
above is needed or guaranteed for each ordinary pulse.

The [open-tail checker](../../../Rule30/LampStopOctaveHalfBand.lean)
handles arbitrary waiting times. The Python generators
[`octave_half`](octave_half.py), [`octave_half_gate`](octave_half_gate.py)
and [`octave_half_triad`](octave_half_triad.py) regenerate finite
certificates checked by the Lean kernel. The
[direct replay](octave_half_replay.py) samples the actual orbit in a
short interval around the source arrival. Its sampling schedule plays
no role in the Rule 30 evolution.

## A second input protocol with a live control bit

The [wake receiver](../../../Rule30/GridRevisitPhaseForkWakeHalf.lean)
accepts a different pulse. It carries a bit u behind the ordinary first
33 sites, while its arrival time carries `34k`. At
`T = 229 + 68⌊k/2⌋`, relative to this receiver's start, the low digit
and `u AND even(k)` coexist at moving positions 5 and 16 relative
to its output.

A [five-cell continuation](../../../Rule30/LampStopOctaveWakeZero.lean)
at positions −5 through −1 supplies the next digit at −4. At T + 22 the
raw cell at −5 is one exactly when u is one and k is divisible by four.
This is a zero test on the low two digits. A delay of four passes just
as zero does. The full pulse date continues to carry the quotient.

The [causal checks](../../../Rule30/LampStopOctaveWakeZeroEdit.lean)
can change either the source wake or the newly generated second digit.
Forcing the latter to b yields `u AND even(k) AND NOT b`. Replaying
five physical delays checks this intervention directly.

```sh
python -m unittest discover -s tests/python/general -p test_lamp_stop_wake_zero.py
```
