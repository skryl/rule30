# Two moving counter heads and one stationary signed comparison

Two independent natural counters are loaded into a finite patch
between fixed alternating and blank tails. Each positive round
decrements both counters. The two low bits of one register are
written by a physical gate controlled by the other. Both new digits
supply the next operation.

The detector is always the word `00101` at physical sites 12 through
16. [The exact timing theorem](../../../Rule30/DoubleRelayBalanceAlarm.lean)
checks every tick, with no clock filter.

* If X = Y, the detector stays silent forever.
* Otherwise write |X−Y| = 2ⁱ times an odd number. Its first match is
  at tick **512X + 13 + tap(i)**. The tap indices begin
  0, 1, 3, 7, 12, 13, 16, 18, 19, 22 and grow strictly.

For example X = 3, Y = 7 gives 1,552 ticks. X = Y = 3 gives an
indefinitely silent run. On that same equal-input row, flipping
one newly written low bit at tick 34 makes the first match occur
at 1,549. Flipping the high bit instead gives 1,550.

## Ordinary machine

[Balance.sim](../../../Rule30/DoubleRelayBalanceProgram.lean) is a
`Two.Realizes` proof for this five-label program.

| Label | Instruction | Positive exit | Zero exit |
|---|---|---|---|
| first | DECJZ X | second | last |
| second | DECJZ Y | first | halt |
| last | DECJZ Y | halt | spin |
| spin | DECJZ X | spin | spin |
| halt | HALT | | |

The first test takes two ticks. When both counters are positive
the second test takes another 510. Equal depletion leads to spin
on a stationary alternating half-line. If Y reaches zero first,
the source can halt before the report. The same physical orbit
continues the subtraction into a signed surplus until contact.

This is a cancellation program. The live X decision has a local
PC and controls an arithmetic gate. The Y zero test uses the
position of the westernmost defect. The program does not supply
a local reusable Y-zero packet at each round or a freely selected
next instruction.

## Input, heads and value

[The encoder](../../../Rule30/DoubleRelayBalanceInput.lean) counts true bits
as X and false bits as Y. Its finite interval has length
103 + 1024X + 1536Y. At tick t use ray j for site t−512X+j.
The two input constructions do not compare the counters.

* On the east put a [48-site marker](../contact/README.md) at
  ray 20+1024X. It travels west by 1024 rays every 512 ticks.
* On rays 0 through 19 put the controller `0xebc9b`, low bit first.
  Its eastern background is blank. The western half depends on Y
  alone. Its first departure from the alternating exterior is at
  ray −35−1536Y, where an expected 0 is replaced by 1.

To construct the western half, start with the 55-bit integer
`0x75e4d9e6d784f1` on rays −35 through 19, low bit first, and put
a 1 at each even ray farther west. Call this row B. Take 512Y
inverse steps under the moving Rule 30 map F, then install the
eastern marker. The inverse is the deterministic recursion

```text
predecessor[j] = current[j] XOR (predecessor[j+1] OR predecessor[j+2]).
```

The blank right boundary starts the recursion.
[Two ten-cell signatures](../../../Rule30/DoubleRelayBalance.lean),
`0xf1` and `0x171`, certify the exact western cutoff. If the current
row has either word at the first defect, every inverse step produces
one of the same words three rays farther west. The proof checks all
four possible unknown boundary pairs. This gives a finite effective
load even for very large Y. The Python implementation evaluates
whole time columns by suffix XOR.

At passage n up to min(X,Y), the first markers lie at
20+1024(X−n) and −35−1536(Y−n). A second observation uses a fixed
sequence of raw binary taps. In the inverse orbit of B, take the
first changed negative ray after 512·2ⁱ inverse ticks. It is
−1−tap(i). The [inverse clock](../../../Rule30/DoubleRelayBalanceClock.lean)
gives i ≤ tap(i) ≤ 34+1536·2ⁱ. The first w samples recover
**Y−n modulo 2ʷ**, including the signed continuation past zero.
The readout uses one cell per bit and calibration against lower
digits. There is no precision in the input.

[Balance.observed](../../../Rule30/DoubleRelayBalanceRead.lean) recovers the
PC, X and Y modulo the requested precision at the live test dates
and their two-tick exits. A bounded search east from absolute site
20 locates the bank without the elapsed count. The same search
bound 512X+2 suffices throughout.

## Which cells do the work

At a test, ray 20 is high exactly for X zero. Two ticks later that
ray carries the choice between the second and last labels. The raw
digits A and B on rays −1 and −2 use the negative residue convention,
so A+2B equals n−Y modulo 4. At +34 that pair gains one on a
positive exit, or holds at zero. A reversal of just the test cell
switches both the two-tick PC and the +34 arithmetic in either
direction. [Balance.control and Balance.reuse](../../../Rule30/DoubleRelayBalanceResult.lean)
prove the switch and the return of both physical operands at +512.

Why does the detector see every nonzero signed value? At marker
contact the reference lower register B turns the row through site
16 into a stationary alternating stripe in thirteen ticks. The
[calibration](../../../Rule30/DoubleRelayBalanceStripe.lean) works for every
possible distant eastern continuation. For a nonzero balance the
[rightmost difference](../../../Rule30/DoubleRelayBalanceDigits.lean) from
this reference is the tap at the exponent of two in the difference.
The rightmost changed site advances one site east every tick.
It first reaches site 12 with the next four sites still intact,
changing `10101` to `00101`.
[The early-time checks](../../../Rule30/DoubleRelayBalanceSilence.lean)
exclude any previous match, including the approach to the station.

The same reasoning gives a causal experiment at any date.
[Balance.released](../../../Rule30/DoubleRelayBalanceSwitch.lean) says that on
an equal-input orbit, flipping just ray −1−i at any tick through
512X+13+i makes that the exact first report. This includes a reversal
of either +34 write in any positive passage. On an unequal orbit
a reversal on the actual reporting ray suppresses the original first
match. The theorem does not require the edited orbit to encode a new
pair of natural inputs.

## Replay

```sh
lake build Rule30.DoubleRelayBalanceResult
python3 -m unittest discover -s tests -p test_double_relay_balance.py -v
python3 -m research double_relay_balance 3 7
python3 -m research double_relay_balance 3 3 --quiet 128
```

The replay checks a finite prefix for equality. The Lean theorem gives
all-time silence. To test both physical write interventions directly,

```python
from research.double_relay.balance.double_relay_balance import release

assert release(3, 34, 0) == 1549
assert release(3, 34, 1) == 1550
```
