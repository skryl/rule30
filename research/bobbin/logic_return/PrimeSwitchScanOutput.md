# A stored choice controls the next writes

The [two-bit sweep](PrimeSwitchScan.md) supports a chain of independently
chosen destination bits. The first pass rewrites a pair. One tick later
the next pass reads the altered pair and uses it to start a chain of
conditional writes. Changing the live input `c` changes **only site −1**
of the initial row.

## Setup

Choose independent bits `x,y` and data `q₀,…,qₙ₋₁`. The logical pairs
in order are

```
(0,1), (x,y), (y OR NOT x,q₀), (q₀,q₁), (q₁,q₂), …
```

Take the first `n+2` pairs. The first two control the operation.
Each subsequent pair supplies one more data bit. The simultaneous
encoder from [Scan.forever](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanInstall.lean)
needs `2n+5` cells including the inlet. Neither the logical setup nor
the encoding of the pairs uses the live input `c`. Any common western
exterior works, including all zeroes.

## Read, change, read again

At a new session starting at tick `t`, the first pair computes and
passes the state `(NOT c,c)` to the second. At tick `t+1` that state
acts on `(x,y)`. At tick `t+2` the next sweep reads their replacements

```
(NOT x, y XOR (c AND NOT x)).
```

The revised selector determines whether to toggle this new operand
once more. On ray 5 at tick `t+3` the resulting bit is

```
z = y XOR (c OR x).
```

The two later uses are observable separately on the orbit. For
`x = 0` the first sweep updates `y` according to `c`, and the second
uses the revised value unchanged. For `x = 1` the first sweep leaves
`y` alone and the second toggles it.

## Independent destinations

For each `i < n`, let `s = t+i+3` and `j = 5+2i`. At tick `s`
three consecutive eastward rays hold the following bits.

| Ray | Value |
| ---: | :--- |
| j | current control, initially z |
| j+1 | 0 |
| j+2 | qᵢ |

At tick `s+1`, ray `j+2` holds `qᵢ XOR current control`. It supplies
the next conditional write. Ray `r` at tick `s` is the ordinary site
`s−r`. These claims are about the physical bits themselves.

[Relay.waiting and Relay.propagate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanRelay.lean)
give the word calculation. [Scan.sessions](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanSession.lean)
and [Relay.readAgain and Relay.relay](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanOutput.lean)
prove every session on the same run, for `t = 4^(n+2) k` and every
nonnegative `k`. The period bound ensures the original data have
returned before the next listed session. The proof does not reuse a
changed value in an earlier record or construct two independent
unbounded counters.

[Native regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_scan_output.py)
checks all 32 cases with two destinations through three sessions, plus a
32-destination chain for each choice of `c,x,y`. The Python fallback
checks one session.

```sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_scan_output
lake build Rule30.BobbinLogicTailPrimeEpochSwitchScanOutput
```
