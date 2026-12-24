# A NAND that preserves the pulse count

A [266-ray gate](../../../Rule30/BobbinRelayRailTwinStageTurnGated.lean)
combines the moving speed marker with a command bit. It leaves an
arbitrary incoming count available. The next speed record can act on the
new marker. Two copies of the gate with opposite speed records give a
candidate for signed arithmetic on the same orbit.

[Replay](bobbin_relay_rail_twin_gated.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated.py) ·
[Two speeds](TWIN_RACE.md) · [Underflow](TWIN_GUARD.md)

## The gate

At tick `t`, ray `n` means site `t−n`. An incoming train consists of
`i` copies of the 15-tick pulse `212012121212020`, then a marker
`012200212` for zero or `012201212` for one. The marker bit `b` and
the count `i` are independent.

Lean checks four forward paths. At the next cut the train has `i+12`
pulses and marker `NAND(b,c)`. The proof assumes the standard four
incoming history trits and the 266 literal gate rays for command `c`.
It makes no assumption about the future beyond the marker. One ordinary
pulse restores the whole gate word. Advancing the reference by 180 ticks
accounts for the twelve new pulses, leaving the old count.

## Signed arithmetic replay

Each instruction has two command bits `c,d`. Write `u = NAND(b,c)`
and `v = NAND(u,d)`. A first speed record adds one if `u` is high.
The second adds one if `v` is low. The final debit spends one pulse.
The resulting pair is `(i+u−v,v)` when the subtraction fits.

| Command | Input marker 0 | Input marker 1 |
| --- | --- | --- |
| 00 | Keep count, set marker 1 | Keep both |
| 01 | Add one, keep marker 0 | Add one, set marker 0 |
| 10 | Keep count, set marker 1 | Subtract one, keep marker 1 |
| 11 | Add one, keep marker 0 | Subtract one, keep marker 1 |

Each instruction occupies 1,958 rays and takes 1,365 ticks. Initially
site −2 supplies the starting marker. Command `j` begins at ray
`22+1958j`. Offsets 156 and 157 are both `c`, and offsets 1,135
and 1,136 are both `d`. All other cells in that record are fixed.
The replay repeats 11 forever after the finite program.

The count readout follows ray `n−1` from the chosen cut, counting
highs 15 ticks apart until the first low. Five ticks after the low,
ray `n−2` supplies the marker. These are optional moving diagnostics.
The underflow check uses only one cell per instruction, at tick
`1354+1365j` and site `−625−593j`. The first low is the candidate
signal for an attempted subtraction at zero.

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated 0 01 01 01 00 --visits 8
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated 0 01 01 01 01 --visits 8
python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated
```

The AVX-512 replay gave the following counts at instruction boundaries.

| Program before the repeating tail | Counts | First low in eight samples |
| --- | --- | --- |
| 01 01 01 00 | 0, 1, 2, 3, 3, 2, 1, 0 | Tick 10,909 at site −4,776 |
| 01 01 01 01 | 0, 1, 2, 3, 4, 5, 6, 7 | None |

Only the adjacent pair for the last `d` differs. The gate and pulse
stability have kernel proofs. These runs are finite checks of the
composed arithmetic and its detector. No command is chosen by an
external reader. The operand stream is prepared in advance. This gate
reads the speed marker, leaving open how to feed the full count's zero
test into a preserving branch, recover after underflow and supply another
independent unbounded register. The detector moves on a prescribed line.
