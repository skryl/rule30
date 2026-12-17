# A generated command that keeps both bits recoverable

On a single autonomous Rule 30 orbit, two stored operands a,b drive
a gate with answer c = f(a,b). Both b and c enter [Duo](../../moving_reel/march_duo/README.md)
storage, wait for any programmed number of cycles and return together.
A cell generated from c becomes the high bit of the next instruction.
It decides whether the machine flips b.

| c | Physical arm | Returned operands |
| --- | --- | --- |
| 0 | `0009` | 1, b |
| 1 | `1009` | 0, NOT b |

The arm is a 13-cell word written in hex with its low bit to the west.
The new operands are the actual inputs of the next round. In a
[separate diagnostic](../../../Rule30/MarchToggleRound.lean), overwriting only
the high bit with d always returns (NOT c, b XOR d). Both branches
preserve the entire later program.

## When is the update reversible?

The [return circuit](../../../Rule30/MarchToggleReturn.lean) always preserves
both b and c. Recover c by inverting the first output and recover b
by XORing the second output with c. Recovering the earlier a also
requires a gate with f(0,b) ≠ f(1,b) for each b. Four gates have this
property, namely a, NOT a, XOR and XNOR. For every sequence of these
gates and delays, the [losslessness theorem](../../../Rule30/MarchToggleLossless.lean)
proves that two runs agreeing on the two operand reads of **any**
round had the same initial inputs.

For example, choosing c = a on every round implements the four-cycle

```text
00 → 10 → 01 → 11 → 00 → …
```

This supplies a lossless option alongside [Switch](../switch/README.md),
whose clear branch merges two cases. The gate and delay schedules
of Toggle are still prepared in advance. These two bits alone do
not give unbounded memory or a cyclic tag halt signal.

## Coordinates

Initialize a and b at sites 12 and 11. The first round starts at
tick 52 with x = −26. For delay k, elapsed times in one round are

| Ticks | Site | Observation |
| --- | --- | --- |
| 26, 52 | x−1, x−14 | a then b |
| 312+52k | x−156−26k | 41-cell storage word for b,c |
| 408+52k | x−185−26k | Recovered 24-cell word for b,c |
| 616+52k | x−289−26k | 33-cell record after swap, two waits and one read |
| 618+52k | x−291−26k through x−279−26k | 13-cell arm ending in c |
| 748+52k | x−343−26k | Next round begins |

A [two-tick shift](../../../Rule30/MarchToggleRay.lean) aligns the recovered
bit with the top position of the arm. [Five passes](../../../Rule30/MarchToggle.lean)
return the pair for either arm. [Feedback](../../../Rule30/MarchToggleProgram.lean)
holds at every round. [Eventually periodic schedules](../../../Rule30/MarchToggleExterior.lean)
use one common eventually periodic west for all four inputs.
[Finite programs](../../../Rule30/MarchToggleFinite.lean) all fit between the
same period-143 west and blank east.

## Reproduce

```sh
lake build Rule30.MarchToggleLossless
make orbit_fast
python3 -m unittest discover -s tests -p test_march_toggle.py
python3 -c 'from research.march.toggle.march_toggle import replay; print(replay("c", 0, 0, 4))'
```

The [replay](march_toggle.py) generates the causal cone of a periodic
program. [Tests](../../../tests/python/march/test_march_toggle.py) cover all 16 gates on
all four input pairs with and without a single diagnostic flip, plus
longer programs. The gate digit is a hexadecimal truth table with
input 00 at the least significant bit.
