# An endless sequence of conditional writes from seven cells

Set sites −7 through −1 to `110110c` and every other site to zero.
The bit `c` is the only input. A single Rule 30 trajectory now supplies
an infinite instance of the [conditional relay](PrimeSwitchScanOutput.md).
Every destination receives the preceding physical output. Each finite
initial portion of the chain repeats indefinitely on the same installation.

## First encounter

Read rays in the frame moving east at one site per tick. Ray `j` at
tick `t` is physical site `t−j`. At tick 1 the computed control on
rays 3 and 2 is `(NOT c,c)`. It acts on the selector and operand
`(0,1)` at rays 4 and 5. One tick later these rays encode
`(1,NOT c)`. At tick 3, a literal `NOT c` appears on ray 5.

At step `i ≥ 0`, set `s = i+3` and `j = 5+2i`. The current output
`bᵢ` starts at `b₀ = NOT c`. The physical sites at tick `s` are

| Site | Ray | Bit |
| ---: | ---: | :--- |
| −i−4 | j+2 | i mod 2 |
| −i−3 | j+1 | 0 |
| −i−2 | j | bᵢ |

One tick later, ray `j+2` holds `bᵢ₊₁ = (i mod 2) XOR bᵢ`.
That same bit is the control for the next destination. The two choices
of the pin give opposite outputs at every step.

## Why the supply lasts

In the frame moving west, the bits from site −2 westward start as
the little-endian word 54. Its packed Rule 30 update gives 50, then
55, then 50 again. Reading the two nearest bits at each date gives
the infinite logical word

```
(0,1), (0,1), (1,0), (0,1), (1,0), (0,1), …
```

[Seven.programFromSeed and Seven.sameSeed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanSeven.lean)
identify this word and prove that every finite prefix uses exactly
the same physical installation. In particular, the alternating
destination data are generated on the blank western background.
They are not an infinite list of freely chosen inputs.

[Seven.endless and Seven.chain](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanEndless.lean)
prove every write and a single coherent [causal path](PrimeSwitchLink.md)
through all of them. The prefix with one more link contains the entire
previous path. On ray 5 the two runs remain distinguishable between
the first write and its use. All later outputs are used immediately.

[Seven.returns](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanEndless.lean)
also proves that for any fixed `n`, the first `n` operations recur
when the start tick is shifted by any multiple of `4^(n+2)`. The
bound depends on `n`. The theorem does not give a common return time
for the whole infinite chain. The sequence of decisions is periodic
in the step index and cannot serve as an independently writable
unbounded tape by itself.

## Replay

The [regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_scan_endless.py)
checks the physical sites at 4,096 consecutive destinations for each
pin value. It checks the first four destinations again after 4,096
and 8,192 ticks. The Python fallback checks 48 destinations.

```sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_scan_endless
lake build Rule30.BobbinLogicTailPrimeEpochSwitchScanEndless
```
