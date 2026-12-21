# An unbounded counter that uses its computed low bit

A finite program of any length runs on a single Rule 30 orbit. Each
instruction takes one literal input cell. The register starts at zero.
Add and subtract can change its parity, and either parity can enable a
later addition of two. The program can use the same parity repeatedly
while growing the counter.

| Code | Operation on the old value N and current input a | Pin offset |
|---|---|---:|
| A | Add a | 139 |
| S | Subtract a, requiring N ≥ a | 91 |
| E | Add 2 if N is even and a is 0 | 37 |
| O | Add 2 if N is odd and a is 0 | 51 |
| W | Write a into the low digit | 71 |
| V | OR the low digit with a | 105 |

All other cases of E and O leave N unchanged. Every instruction
uses 246 rays and 168 ticks. The result at ordinary **site 0** at
tick `33 + 168m` is high exactly when the final count is positive,
for a legal m-instruction program. The orbit also physically exposes
the magnitude after every command.

## Replay

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_signed AAEOAOESSS 1100100111
python -m research.general.grid_revisit.grid_revisit_majority_signed AOOO 1000
python -m research.general.grid_revisit.grid_revisit_majority_signed AOOO 0000
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority*.py'
```

In the first example, the measured counter values, including the start,
are `0 1 2 4 4 5 7 7 6 5 4`. The final bit is high at tick 1713.
In the second example the first input arms all three later additions.
The count runs through 1, 3, 5 and 7. Changing just the first pin to 0
keeps the count zero throughout. The same test with any number r of O
instructions gives a separation of `1 + 2r`.

## The pulse register

At an instruction boundary the high part i is a train of i copies of
the twelve-tick trit word `200212201220`. The following marker stores b.
The value is `N = 2i + b`. A trit records the effective pair immediately
east of a moving boundary. The two markers are `20020201222` for zero
and `200212200020` for one.

A and S change the marker to b XOR a. A issues an additional full pulse
when both bits are high, which carries into i. S spends one extra pulse
when b is low and a is high, which borrows from i. E and O keep the
marker and conditionally add one pulse. Each plate includes a common
14-pulse allowance, spent by advancing 168 ticks. No resets or edits
are made between commands.

## Coordinates and checks

The initial row is blank outside
`[−33−168m, 39+78m]`. The template depends on the program. The
operand of command j, indexed from zero, is the literal cell at

```
39 + 78m − (72 + 246j + pin offset).
```

Every other cell is independent of the inputs. After j completed
commands the physical nonzero flag is at tick `t = 33+168j` and site
`z = 78(m−j)`. The full value can be read by scanning pairs.

| For r starting at 0 | If r < floor(N/2) | At r = floor(N/2) |
|---|---|---|
| Cell at (t+12r, z+12r) | 1 | N mod 2 |
| Cell at (t+12r+4, z+12r+4) | 0 | 1 |

The second cell ends the scan. The first cell then supplies the low bit.
The diagnostic decoder measures the whole trace. A separate
`answer` routine requests only the single final nonzero flag.

## What is proved

[Carry](../../../Rule30/GridRevisitMajorityCarry.lean) and
[Reward](../../../Rule30/GridRevisitMajorityReward.lean) check all
physical branches. [Counter](../../../Rule30/GridRevisitMajorityCounter.lean)
and [Instruction](../../../Rule30/GridRevisitMajorityInstruction.lean)
prove the arithmetic and the composition invariant.
[Script](../../../Rule30/GridRevisitMajorityScript.lean) proves
`read`, `endPair`, `lowDigit`, `positive` and `answer`.
[ScriptPins](../../../Rule30/GridRevisitMajorityScriptPins.lean)
proves `valueAt`, `common`, `distinct` and `edit` in
`Rule30.Grid.Revisit.Majority.Signed.Script`.

The running low digit is available as physical control. The zero flag
and higher digits are measurable, but these six commands cannot yet
branch on zero while preserving an arbitrary positive value. The command
stream is preloaded and the legality condition excludes subtraction
from zero. The separate [majority detector](MAJORITY.md) compares an
arbitrary population to a threshold by a local spacetime event.

The [two-digit adder outlet](MAJORITY_PROMOTE.md) also uses the next
digit for a final operation with an independently loaded operand.

The [table lookup](MAJORITY_LOOKUP.md) uses W and V to combine two
separate literal cells at the selected address, then increments the result.

A [zero-sensitive continuation](MAJORITY_SIGNED_ZERO.md) now feeds
the computed flag to serial arithmetic and a stationary all-time
detector. A separate continuation selects a 24-tick memory clock.
Neither turns the zero test into an arbitrary new signed instruction.
