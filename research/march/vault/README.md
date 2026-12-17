# Two moving bits and a delayed Boolean operation

Two adjacent cells hold the inputs. One Rule 30 orbit can carry both
values west indefinitely. A second construction carries them for any
prescribed number of transfers, evaluates **any of the 16 two-input
Boolean functions** in one further transfer, and carries the answer
in a reusable record. Both use the [March](../../moving_reel/march/README.md)
speed of 13 cells west every 26 ticks.

## Loading and keeping both bits

At station k, read the 13 cells starting at −13k at tick 26k.
Hexadecimal words list the first cell in the low bit. The data start
at station zero with word `0x3a3 + 8x + 16y`. All four runs of a
given program agree off sites 3 and 4. One transfer loads the pair.

| x | y | Initial word | Record after loading and each hold |
| --- | --- | --- | --- |
| 0 | 0 | 0x3a3 | 0x17d2 |
| 1 | 0 | 0x3ab | 0x12d2 |
| 0 | 1 | 0x3b3 | 0x18f7 |
| 1 | 1 | 0x3bb | 0x084a |

The [indefinite memory theorem](../../../Rule30/MarchVaultState.lean) uses a
single shared western tape with a finite transient and a periodic
exterior. The east is blank after the initial data. Nothing in that
construction depends on how long the memory is observed.

## Selecting an operation

Choose n holds before the gate and m afterwards. The [finite tape](../../../Rule30/MarchVaultTape.lean)
has n+2+m commands, with a fixed phase of period-143 Flare on the west
before site −845(n+2+m). The installer only uses n, m and the truth
table to choose this tape.

At transfer n+2 the 13-bit result is `0x17d2` for true and `0x12d2`
for false. These are two of the ordinary input records above.
At that transfer and through all m further holds one can read the
result directly at offset 8. The truth table is a four-bit number f.
The result is bit x+2y of f. For instance, 6 computes XOR.

[The command definitions](../../../Rule30/MarchVault.lean) specify a 13-bit
arm and two temporal words per transfer. [The checker](../../../Rule30/MovingReelMarchDriveRun.lean)
allows both eastern boundary choices at every tick. It checks the
conditions for restoring the whole western continuation. [All 64 gate
cases](../../../Rule30/MarchVaultTable.lean) pass in the Lean kernel.
[The composition proof](../../../Rule30/MarchVaultResult.lean) establishes the
literal reading for every n and m. The [independent replay](march_vault.py)
constructs the initial tape from its last command backwards.

```sh
lake build Rule30.MarchVaultResult
python3 -m unittest discover -s tests -p test_march_vault.py
```

These are two bits of reusable storage. The gate date and operation
are supplied with the finite tape. There is no instruction here for
acquiring arbitrarily many newly generated queue inputs or deciding
when to perform the read.
