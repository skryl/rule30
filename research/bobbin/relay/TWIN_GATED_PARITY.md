# A physical parity gate at the checkerboard boundary

A 51-cell receiver lets Rule 30 combine the parity of a generated
pulse count with a second computed bit. Their NOR determines whether
a missing high at the checkerboard boundary reappears two ticks later.
All four assignments can be compared at the **same site and tick**.

[Half adder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityAdder.lean) ·
[Boundary switch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityTransfer.lean) ·
[Common coordinates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityPaired.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity.py)

## Input and receiver

Start with the 22-cell header and any `k` literal [signed counter](TWIN_GATED.md)
instructions. The claim assumes each of these instructions has enough credit
to complete its debit. The final count is `i` and the moving marker is `b`.
A program may contain both increments and decrements.

Ray `q` is site `t−q` at tick `t`. Beginning at ray `n = 22+1958k`, load
the low 51 bits of `0x558d0faf203d5`, least significant first, then
extend the checkerboard forever to the west, high on even sites. The east
stays initially blank beyond site zero. The [literal pairs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityLoad.lean)
in the header and program are unchanged. Neither `i` nor `b` is needed
when constructing the receiver.

Four ticks later its word is `0x556ecbf5171df`. Each complete pulse
[swaps](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityPulse.lean)
that word with `0x20882bf5171df` and reverses the ray phase of the infinite
checkerboard. There are `R = 91k+i` pulses. At tick `t₀ = 4+15R` the
actual receiver phase is `p = R mod 2`. The marker then arrives.
One can observe this release as the first low on ray `n−1` sampled from
tick 4 every 15 ticks. Five ticks later ray `n−2` gives `b`.

## Two physical outputs

After the marker, the proofs allow every continuation of the eastern
inputs. One calculation uses offsets from release. At `t₀+26` the cells
on rays `n+29` through `n+36` in increasing ray order hold

```
b  b  ¬b  ¬b  p  0  0  ¬p
```

Two local updates later, rays `n+33` through `n+36` hold
`p XOR b`, `p XOR b`, `S`, `¬S`, where `S = NOR(p,b)`. These include
the sum and carry of `¬p` and `¬b`. The next Rule 30 update yields
`NAND(p,b)` on ray `n+35`.

The other output synchronizes the two phases. Define

```
T = 37 + 30 floor(R/2)
A = T − n − 43
```

At `T` all sites strictly west of the even site `A` match the stationary
checkerboard. Site `A` is low. The only variable in the four-site
junction is `S`, already present at `A+1`. Here the columns are
**physical sites in increasing order**.

| Tick | A−1 | A | A+1 | A+2 |
| --- | --- | --- | --- | --- |
| T | 0 | 0 | S | 0 |
| T+1 | 1 | S | S | |
| T+2 | 0 | ¬S | | |

The [two local steps](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityRepair.lean)
restore the whole checkerboard through `A` exactly when `S=0`.
The junction and half adder both use the computed phase and marker.
For odd `R` the junction occurs ten ticks **before** the half-adder output.
The two steps from the junction to repair always use its actual carry cell.

## Arbitrarily early operands

Use only records `0d`. Then each high `d` adds one, each low keeps the
count, and the last marker is the complement of the last `d`. Fix that
last operand high. The [program theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityPrograms.lean)
makes site `A` at tick `T+2` the parity of the number of earlier low
operands. In general both coordinates depend on the generated count.

For an input-independent comparison, choose any `m ≥ 0` and any of the
first `2m+2` instructions. Place `p` on that instruction's `d` pair and
ones on the other pairs of that prefix. Append the two operands `b, ¬b`.
The final count is `2m+2+p` and the marker is `b`. For **every** such
choice, `T = 5527+2760m` and `A = −2370−1156m`. The selected pair can be
the first operand, an unbounded distance from the receiver. The switch
alone writes `p OR b` at `A` two ticks later.

| p | b | Pulses at m=0 | Four sites at T | A at T+2 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 366 | 0010 | 0 |
| 0 | 1 | 366 | 0000 | 1 |
| 1 | 0 | 367 | 0000 | 1 |
| 1 | 1 | 367 | 0000 | 1 |

The AVX-512 replay checked 32 paired programs through `T=13807`, including
the 51-cell receiver at every pulse. The Lean proofs apply for unbounded
program length. The construction uses a terminal receiver. Returning a
usable count and a control bit to another instruction after this switch,
and recognizing a halt intrinsically, remain open.

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity
python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity
```
