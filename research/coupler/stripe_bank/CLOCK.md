# One set of growing addresses for every input

Encode any finite word on the same two fixed periodic exteriors.
The bits themselves appear at fixed tap positions at time zero.
All later ranks, even those far beyond the last loaded bit, have
**the same addresses, settling bounds and control tables** across
inputs. Every pair of different words of a given length repeatedly
chooses different memory operations at each higher controller,
at the same place and the same time in the two runs.

The construction combines the [full-degree writes](DEGREE.md) with
the [downstream memory test](../stripe_quartet/SIGNAL.md). It also
has a precise limitation. All these encodings are different
**time shifts of one moving orbit**. They carry information by
phase. A single periodic target would eventually repeat, and the
sequence of gates has no demonstrated instruction compiler.

## How to prepare the input

Start the reference row with the period-28 background through site
zero and zeros to the east. Write ray j for physical site j−t at
time t. Let Jᵢ be the clock tap at rank i and Pᵢ = 4 × 2^i. Given
n+1 bits, begin at reference date S = Jₙ Pₙ + 4.

1. Visit i = 0 through n. If the bit at Jᵢ disagrees with the desired
   bit, advance Pᵢ ticks. This complements the bit at Jᵢ and preserves
   every earlier tap. The resulting date D is a multiple of four in
   the interval S ≤ D < S + 2Pₙ.
2. Use the resulting row in moving coordinates as the actual initial
   state. Through zero the original periodic background has returned.
   Beyond 2D the row is blank, by finite propagation. A single patch
   length 2(S + 2Pₙ) therefore works for all these words.
3. Let the row evolve. In moving coordinates every new sample at
   elapsed time t equals the original at D+t. Only ranks through
   n are needed for preparation. All ranks above n are generated
   during execution.

Varying one logical input can change many cells of this finite patch.
The proof also gives a loading for any specified word at a chosen
later time. It uses the inverse of the triangular register update.

## Why this fixes the addresses

The tap of rank m is uniquely determined by a repeating prefix
followed by a bit which complements after Pₘ ticks. Both properties
persist after a time shift. All choices of D return the background
to the same phase. Once a rank settles, matching its lower bits
and the date modulo four fixes the entire preceding half-line.
Thus the same one-step and four-step control laws work for every
loaded width at the same physical positions.

At Jₘ+8, with m ≥ n, take any two distinct loadings of n+1 bits.
After a common setup bound, each block of 2Pₘ consecutive ticks
contains an instant with all of these properties.

* The targets agree. The two bits giving the current instruction
  differ as a pair.
* The next targets disagree.
* Those new targets select opposite types of operation on the memory
  at Jₘ+9. One retains dependence on the old memory and the other
  gives a constant. Both operations are performed by ordinary Rule 30.

The witness date inside the block can depend on the pair. The
address, window and launch time are common. This proves repeated
different actions, without claiming that all input words are
distinguishable by a single bit at the same instant.

## Reproduce four rows

For two inputs the common patch is 1,928 cells long. The input taps
are at 30 and 118. In the native replay the reference dates for
00, 01, 10 and 11 were 956, 948, 960 and 952. We checked each pair
at both the local target and the one beyond the next generated tap.

| Pair | First split from 1536 at ray 126 | First split from 434000 at ray 214132 |
|---|---:|---:|
| 00, 01 | 1537 | 434007 |
| 00, 10 | 1536 | 434000 |
| 00, 11 | 1536 | 434000 |
| 01, 10 | 1536 | 434005 |
| 01, 11 | 1536 | 434004 |
| 10, 11 | 1538 | 434003 |

The [native replay](coupler_stripe_bank_clock.py) samples four raw
cells from each independently evolved patch. Each reported date
gives the equal old targets. The split is visible one tick later.
The split dates and the shorter observed settling times are finite
checks. The [third address](../../../Rule30/CouplerStripeBankClockChart.lean)
is now formally linked to the clock. With at least three bits loaded,
[ordinary binary increment](../../../Rule30/CouplerStripeBankClockCount.lean)
on the first three bits holds every four ticks from time zero, for
every choice of all the higher bits. The [intervening updates](../../../Rule30/CouplerStripeBankClockLaw.lean)
are included in the four-phase table in [the single-tick study](DEGREE.md).

[Row shift](../../../Rule30/CouplerStripeBankClockRow.lean) ·
[Finite loading](../../../Rule30/CouplerStripeBankClockLoad.lean) ·
[Controller initialization](../../../Rule30/CouplerStripeBankClockInput.lean) ·
[Common gates](../../../Rule30/CouplerStripeBankClockGate.lean) ·
[Memory operations](../../../Rule30/CouplerStripeBankClockSignal.lean)

```sh
lake build Rule30.CouplerStripeBankClockSignal
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_clock
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_clock
```
