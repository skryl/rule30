# An exact delay before a controlled write

Choose any positive integer n. One finite patch on zeros sets the
delay for **all eight inputs**. Changing an input changes one site.
After the initial row, every cell follows Rule 30.

| Moving site at tick t | Initial value | Role |
|---|---|---|
| t − 5 | s | enable and clock |
| t − 6 | a XOR p | data |
| t − 7 | b XOR q | target |

The remaining patch occupies sites −4 through 184n − 5. Both p and q
and all these 184n bits depend on n alone. There is no encoded answer.

Compare the enable cell on its ray with its value 46 ticks earlier,
starting at tick 46. The **first** disagreement is at T = 92n for
every input. On the next tick read just the target, site T − 6.

```text
run(row, T + 1)[T − 6] = b XOR (s AND a)
```

This gives the target output of a Toffoli gate. The statement concerns
one output. It makes no promise that the other two cells simultaneously
display their original values.

## Why the timing and the gate agree

1. Start with the [moving memory](TWENTY_THREE_STRIKE.md) and the
   [first exceptional primary write](../../../Rule30/BobbinRelayRailTwentyThreeStrikeTurn.lean)
   on its first tile, with lead 4n and zero payload. The write comes
   late enough to keep the preceding T ticks. The inactive primary
   trace repeats every 46 ticks. Keep the eastern part of the light
   cone from the start of those T ticks. Reset the three input sites
   **in the initial encoding**. Changing s complements its whole trace
   because each update XORs the primary bit with an eastern command.
   Neither of the other inputs can influence that trace.
2. Write X, A and B for the moving enable, data and target. Each
   update is B′ = B XOR (A OR X). Toggling a complements A at every
   tick. It therefore toggles the difference at B precisely when
   X = 0. Two equal blocks of 46 ticks have an even total number of
   such zeros. At every tick 92j through T the target is independent
   of a. For s = 1 the tick immediately after each earlier such
   boundary is also independent of a. Other times can show data
   dependence.
3. At T, X = 1 − s. The next update always flips B when s = 0
   and XORs in A when s = 1. Use two calibration runs with raw A
   and B initially zero. If their values at T are A₀, B₀ and A₁, B₁,
   take q = 1 XOR B₀ and p = q XOR B₁ XOR A₁. Substitution gives the
   displayed answer for both choices of s.

[Finite support and light cone](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDial.lean) ·
[Timer](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialTime.lean) ·
[Three inputs](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialPins.lean) ·
[Cancellation](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialCycle.lean) ·
[Polarities](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialGate.lean) ·
[Bounded search and encoder](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialFind.lean) ·
[First report and raw answer](../../../Rule30/BobbinRelayRailTwentyThreeStrikeDialRead.lean)

## Replay

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_dial 11
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike_dial
lake build Rule30.BobbinRelayRailTwentyThreeStrikeDialRead
```

The [encoder](bobbin_relay_rail_twenty_three_strike_dial.py)
uses packed bits. A separate native evolution checks the carrier,
the cut and all eight traces on physical rows. At n = 11 the carrier
first differed at tick 13,473. The new input occupied 2,027 cells,
with both polarities inverted. AVX-512 found the first disagreement
at tick 1,012, site 1,007, and the answer at tick 1,013, site 1,006.
In binary input order s,a,b the answers were 0,1,0,1,0,1,1,0.
The [tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twenty_three_strike_dial.py)
also check a scalar evolution for n = 1.

The proof covers every positive delay parameter. The size of the
patch is linear in n. The proved search bound for preparing it is
much larger. A finite reader can compare the two enable samples.
The stopping date here is chosen by the encoder. It does not detect
the end of an unbounded computation.
