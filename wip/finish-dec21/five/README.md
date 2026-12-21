# Six-pulse carry handoff

The Lean series `Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarry*.lean`
checks the following on ordinary Rule 30 orbits. The namespace ends with
`Field.Pair.Prime.SixPulse`.

* `Input.projection`, `outside`, `stable`, and `budget` give a stencil of positive
  literal copies and constants with a blank east and a fixed 240-cell
  periodic west. The layout depends only on the weighted program.
* `Input.first` proves the first appearance of 111101 at the six sites starting
  at −wall−48, with every earlier tick excluded. `Input.faithful` says the
  first hit times for the same program agree exactly when their weighted
  Boolean formula scores agree. The receiver fires on every input. Decoding
  the numerical score from arrival time still takes an external reader.
* `Input.raw` uses the pre-shift tape, two ticks earlier than the literal
  board. Count i = B + score with B a program-only multiple of twelve.
  `generated` and `acts` on this tape expose the quotient parity
  floor(i/6) mod 2 at an actual cell every 336 ticks after the report,
  moving west by 144 cells per cycle. The first tile adds this bit to
  i mod 6 and the later tiles restore the starting pair. A diagnostic flip
  of this one cell toggles a full 12-trit Q pulse. The natural run has no
  edits. The proof of this intervention currently uses the pre-shift tape.

## Reproduction and open work

The Lean kernel checked the finite trace certificates. From the repository
root, run the [independent replay](check_replay.py) on the literal board.

~~~sh
make orbit_fast
python -m wip.finish-dec21.five.check_replay
~~~

The AVX-512 run checked all twelve offsets using constant programs.
It then held the program `5·(¬x) + 6·(¬y)` and the six sites starting
at −430,584 fixed. Each run searched every tick from launch for the
first `111101`. Only input copies changed.

| x | y | Score | First tick |
| --- | --- | ---: | ---: |
| 1 | 1 | 0 | 1,014,832 |
| 0 | 1 | 5 | 1,015,016 |
| 1 | 0 | 6 | 1,015,045 |
| 0 | 0 | 11 | 1,015,264 |

This checks the first arrival on the shifted board. The later intervention
on the raw tape remains separate.

To reconstruct the board, use the opcode stream from
`bobbin_relay_rail_twenty_three_prime_tally.py` without its terminal read.
Append `0001011` repeated (5 × (1 + fee)) mod 12 times to the field tiles,
then repeat `00020020212` forever in the west. These are tile indices.
Apply the same two-tick phase shift to the entire stock as to the positive
literal program. The constant baseline is 1 + fee + 7 × repetitions.
The date is 240 × floor(i/6) + offset − 2. For the six residues the offsets
are 114,165,195,231,261,298 on even quotient and 87,117,191,233,262,306
on odd quotient.

First extend the two-tick projection argument to the causal gate. Then seek
interchangeable 240-ray plates with equal gains and different live state
updates to feed the generated bit to a later independent computation.
The present periodic plate restores its own pair. No unbounded mutable
program or universal halt equivalence follows.
