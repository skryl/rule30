# Two generated digits drive a full adder

A [signed counter](MAJORITY_SIGNED.md) program produces an arbitrary
nonnegative value N. Its low bit and **the next bit up** both participate
in the last addition. A separate initial cell supplies a fresh bit a.
The old digits, both new digits and the carry appear together on one
ordinary Rule 30 row. The quotient is still present in the arrival time.

For example, `AOOO` on `1000` creates 1, 3, 5, 7. With a set to 1,
the result arrives at tick 864. Its low two bits are 00 and its carry
is 1. The first marked sample has index 1, giving 4 × (1 + 1) = 8.
The same row with just the first pin cleared computes 0 + 1 instead.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_promote AOOO 1000 1
python -m research.general.grid_revisit.grid_revisit_majority_promote AOOO 0000 1
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority*.py'
```

## Input and output

For m commands the nonblank patch fits inside
`[−223−168m, 39+78m]`. Keep the existing single input site for each
signed command. Put a at site `−215−168m`. All other cells are fixed
for the program. As before, every subtraction must be legal.

Start at r = 0 and advance one sample at a time. Take sample r on
tick `168(m+1)+24r`. The first high marker occurs at r = floor(N/4).
Write b for N mod 2 and q for floor(N/2) mod 2.

| Site at that sample | Cell | Meaning |
|---|---|---|
| 24r − 41 | q | Second old digit |
| 24r − 44 | 1 | First marked sample |
| 24r − 45 | b | Low old digit |
| 24r − 47 | b XOR a | New low digit, on the initial operand's rightward ray |
| 24r − 51 | q XOR (b AND a) | New second digit |
| 24r − 55 | q AND b AND a | Carry into the quotient |

The replay measures this marker and these five bits. The formula
`4(r + carry) + 2 × new_second + new_low` recovers N + a.
The automaton produces the bits with no callbacks. The sample scan
is an external decoder. This outlet does not yet represent the result
as another input to the same signed instruction stream.

## Why the second digit is live

The previous register encodes only b in its terminal marker. The
remaining bits determine the number of twelve-tick clock pulses before
that marker. The additional 176-ray field `1101100101` puts the incoming
pulses into pairs followed by a final burst. There are
`6 + 7m + floor(N/4)` complete pairs. A single remaining pulse appears
at the start of the burst exactly when q is high.

A 15-ray receiver returns to the same state after each complete pair.
Consequently it sees the difference between a short burst and that
burst prefixed by one pulse, for an arbitrarily long register.
The proof checks its response in all eight combinations of q, b and a.
The earlier 24-tick samples of the marker are low.

[Promote](../../../Rule30/GridRevisitMajorityPromote.lean) gives the
incoming burst. [PromoteGate](../../../Rule30/GridRevisitMajorityPromoteGate.lean)
proves the paired-clock invariant and truth table.
[PromoteLoad](../../../Rule30/GridRevisitMajorityPromoteLoad.lean)
connects the receiver to the signed counter.
[PromoteRow](../../../Rule30/GridRevisitMajorityPromoteRow.lean)
proves `first`, `result` and `add` in ordinary coordinates.
[PromotePins](../../../Rule30/GridRevisitMajorityPromotePins.lean)
proves `outside`, `operand`, `separate`, `wired` and `common`.
