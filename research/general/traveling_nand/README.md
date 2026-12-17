# A traveling NAND writes into fresh cells

Two raw input bits X and Y determine a moving front on fixed periodic backgrounds. At **every** integer n ≥ 0,

```
tick    1990 + 390 n
site    −522 − 96 n
bit     NAND(X,Y)
```

These are ordinary Rule 30 coordinates. Each answer is one unmodified cell. **At every earlier tick, that stationary site and every site to its left agree with the uncut periodic background on all four orbits.** The background value at the sample is zero. A zero answer leaves the cell unchanged relative to background. [FrontAbsolute.new_site](../../../Rule30/FrontAbsolute.lean) proves this.

Every absolute site at or left of −518 has a common arrival time for all eight layouts below. All earlier rows on that half-line are unmodified background. At arrival, comparing the one target cell to its known background phase gives the gate value. The schedule above picks sites and times when the background bit is zero.

There is a second schedule at tick `1941 + 390 n`, site `−513 − 96 n`. It gives the same literal answer. Here freshness refers to the moving coordinate j at physical site j+t on tick t. At every earlier tick the moving coordinate −2454−486n and all coordinates on its left agree with background.

The two possible fronts remain exactly 19 sites apart. From tick 1941 onward the leading difference advances 96 physical sites left every 390 ticks, an average velocity of −16/65. The gate value can also be read at **every** intervening tick by XORing one fixed position for that tick with its background phase.

## Reproduce the orbit

The following layout runs left to right through positions −20 to −1. Put the two literal input bits in the indicated slots. All positions from zero rightward are zero. Going left from −21, repeat the 19 bits `1010010000111010100` in that order.

```
NAND          Y00X1100000100010001
Y implies X   00YX1100000100010001
```

The layouts differ only in the location of Y. Each has the same background. The X input of both circuits is at −17.

| X | Y | NAND at −522, −618, −714, … | Y implies X at those sites |
| --- | --- | --- | --- |
| 0 | 0 | 1 | 1 |
| 0 | 1 | 1 | 0 |
| 1 | 0 | 1 | 1 |
| 1 | 1 | 0 | 1 |

```
python3 -m research front 11 --check
python3 -m research front 10 --gate nand
python3 -m research front 01 --gate imp
```

The check exercises all eight combinations, nine fresh measurements per combination and the simultaneous write operations below. The two layout proofs are in [FrontFan](../../../Rule30/FrontFan.lean) and [FrontAbsolute](../../../Rule30/FrontAbsolute.lean).

## One input also drives a recurring write

At ticks `159 + 256 k`, the same row operates the [retained bank](../fresh_storage/README.md). Its moving sites A, X, Y, T are −16, −17, −18, −19. Between offsets +113 and +139 it toggles exactly Y or T. The choice of T is X input XOR the parity of k. Thus the X bit controls indefinitely many real updates while also participating in the traveling gate.

For the implication layout, both inputs enter the bank. At its first entry the four wires hold `0, ¬X, ¬Y, X AND Y`. Each early read uses the selected bit. The late selective write hands the updated triple to the next read unchanged across the last 12 ticks.

This layout comes from the row in [Fresh storage](../fresh_storage/README.md) at tick 9, translated to place its right blank edge at zero. With X and Y both one, implication mode is exactly that row. Changing just X here suppresses the first arrival in the earlier example. The change switches all future choices in the bank and shifts the actual disturbance front 19 sites to the right indefinitely.

## Why the front keeps moving

The nontrivial step is closing an invariant against possible influence from cells behind the front. The certificate fixes a left half-line and allows a finite family of short continuations, with everything farther right arbitrary.

1. At a cut, take every allowed continuation. Append every combination of a few additional bits. The two preceding bits are already known from the left half-line.
2. Apply the Rule 30 update. Every allowed output agrees on a short leading prefix. Add these common bits to the known region and verify that each remaining output belongs to the next family.
3. Repeat for 390 ticks. The known prefix gains 294 sites in the frame moving left. This is a displacement of −486 sites in the frame moving right, or −96 sites in ordinary coordinates.
4. The translated known half-line and the allowed family are back in the starting relation. Induction gives every future repetition. The proof also records how far the guaranteed region extends on each of the 390 intermediate ticks.

The kernel checks all 57,967 continuation transitions. The search used families expanded to at least 100 possibilities before each step. This number was a search parameter. The proof checks the actual inclusions. It also verifies the exact initial conditions of the two gate layouts and the full leading-difference profile.

```
python3 -m research front_certificate | cmp - Rule30/FrontTable.lean
python3 -m research front_certificate --profile
```

The second command reconstructs the packed positions in `FrontProfile.lean`. No search program enters the proof.

| Lean files | Result |
| --- | --- |
| [FrontGuard](../../../Rule30/FrontGuard.lean), [FrontPass](../../../Rule30/FrontPass.lean), [FrontTable](../../../Rule30/FrontTable.lean) | Continuation sets, soundness of the transition checks and a complete 390-step certificate |
| [FrontLaunch](../../../Rule30/FrontLaunch.lean), [FrontRepeat](../../../Rule30/FrontRepeat.lean) | Initial agreement and translated closure |
| [FrontProfile](../../../Rule30/FrontProfile.lean), [FrontSignal](../../../Rule30/FrontSignal.lean), [FrontFresh](../../../Rule30/FrontFresh.lean) | Intermediate positions and the single-bit arrival experiment on the original row |
| [FrontGate](../../../Rule30/FrontGate.lean), [FrontFan](../../../Rule30/FrontFan.lean) | Raw inputs, NAND, implication and the entire untouched half-line before each measurement |
| [FrontBoth](../../../Rule30/FrontBoth.lean), [FrontMotion](../../../Rule30/FrontMotion.lean) | Simultaneous retained activity, exact front displacement and readout at every tick after launch |
| [FrontAbsolute](../../../Rule30/FrontAbsolute.lean) | Freshness at fixed physical sites, common arrival times and the literal stationary schedule |

The traveling gate broadcasts one answer. It remains open how to use a newly reached answer as a new operand in an unbounded sequence of interacting gates.
