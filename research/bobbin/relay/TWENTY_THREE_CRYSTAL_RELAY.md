# Reusing a generated carry

A short Rule 30 adder now sends the value of its generated carry cell
into the next adder. The next digit sees a physical M marker. No carry
values are supplied by the initial tape after the first header.

## One step

Use ray index `n` for physical site `t − n` at tick `t`. At a cut of
index `n`, the two preceding rays encode an incoming temporal trit as
`min(2, 2*x[n−1] + x[n−2])`. In chronological order M0 starts with
`20020201222` and M1 with `200212200020`. Either marker can carry the
previous digit's bit `c`. The gate takes two fresh inputs at rays
`n + 1` and `n + 6` in its initial frame. The following times are relative
to this frame.

| Tick | Ray | Ordinary Rule 30 value |
| --- | --- | --- |
| 0 | n + 1 and n + 6 | a and b |
| 10 | n + 6 | a XOR b XOR c |
| 10 | n + 8 | majority(a,b,c) |
| 35 | n + 50 | complement of the majority |
| 120 | cut n + 189 | M carrying the majority, with the requested suffix intact |

The first 51 rays are the low bits of `0x4da7a0ac52cac | (a << 1) |
(b << 6)` in least-significant-first order. At tick 35 the next part
of the tape has seen **one common history** over all eight inputs. The
first bit that matters to the next receiver is the complement above.
The same 138-ray receiver, from `BobbinLogicTailBoundaryPulseRaw`,
therefore works in all cases. An earlier standalone version instead
takes six Q pulses, three raw inputs at offsets 0, 2 and 5, and emits M
at tick 149 after 199 rays.

The common history also holds in a separate intervention experiment.
Force only ray `n + 8` at tick 10 to either bit `z`. The new marker
becomes M carrying `z` with exactly the same requested suffix.
This checks that the tapped carry drives subsequent behavior. The
addition result uses the untouched run.

## A second step that preserves both results

A different 146-ray gate with pins at offsets 4 and 5 delivers the
entire two-bit answer as a reusable Pair marker. Start with M carrying
`c` and let `r = a+b+c`. At tick 41 ray `n + 55` carries the low bit.
At tick 96 the following table holds at cut `n + 146`, together with
the requested suffix. At tick 98 ray `n + 145` carries the high bit.
Both output cells are from the same untouched trajectory.

| r | Marker | Pair bits | Chronological trits |
| --- | --- | --- | --- |
| 0 | O1 | 01 | 200212200020 |
| 1 | O2 | 00 | 20020201222 |
| 2 | O3 | 10 | 202121212 |
| 3 | O0 | 11 | 12202122 |

The two Pair bits are the carry and its equality with the sum bit.
This is a genuine four-way input to all subsequent Pair commands.
The ordinary M relay above remains useful when only the carry is
needed for the next step.

The `Toggle` gate consumes that generated Pair without replacing the
stock. Its own 132-ray block has a single raw control bit `e` at offset
1. On inputs `(x,y)` it emits `(x, y XOR ((!x) AND e))`. Following the
arithmetic step, the generated carry controls this gate. The effective
result becomes `r XOR e` for `r < 2` and stays `r` otherwise. The exit is
at tick 180 and cut `n + 278` with the requested continuation intact.
The isolated toggle has one literal site. With the preceding arithmetic
step in place its input can affect several prewound time-zero sites.

## Two ways to connect arbitrarily many digits

The initial 16 rays are `0xf47f` or `0xf67f` in the same bit order. Only
ray 9 differs between the two choices of initial carry.

* **Direct.** Concatenate by preparing each continuation through the
  earlier input histories. Stage `i` starts at tick `120*i`, cut
  `16 + 189*i`. Each output position is independent of the data. Any
  pair of infinite bit streams admits a single initial tape. The proof
  constructs its finite prefixes by stability. The first `m` digits
  need just `16 + 189*m` time-zero rays, with zero elsewhere.
  Prewinding can mix many input bits in a single initial ray. No
  periodicity is claimed for the infinite supply.
* **Shielded.** A shield after each stage repairs the prior history to
  whole Q pulses. With `j` prior pulse periods at entry, put
  `k = 10 + j`. This stage consumes `189 + 168*k` rays in
  `120 + 108*k` ticks and the next age is `10*k`. The first two stages
  and header occupy 20,554 rays. Every initial block depends only on
  the two bits of its own digit, independently of the launch carry,
  the previous digits and every following digit. This permits arbitrary
  functions of those two bits in the block, with exponential cost in
  the number of digits.

The existing [passive field](bobbin_relay_rail_twenty_three_field.py)
also supports addition. This experiment isolates a shorter carry
path with a direct causal intervention, and gives explicit alternatives
for preparing the successive gates. Even infinitely many carry updates
with preloaded operands require only one evolving Boolean state.
This does not supply a universal machine or an intrinsic halting test.

## Proof and replay

All Lean files below have prefix
`Rule30/BobbinRelayRailTwentyThreeParallelFieldCrystalDial`.

| Files | Main results |
| --- | --- |
| `Isolate{,Flow,Mark}` | Three raw inputs and the Q-entry intervention |
| `Dual{,Mark,Read}` | Complete two-bit output as a Pair marker and both raw taps |
| `Toggle{,Mark,Live}` | One-control Toffoli and its use on the earlier generated Pair |
| `Relay{,Flow,Mark}` | Two inputs and M-entry, `RelayAdder.run` and `intervention` |
| `RelayShield`, `RelayLine` | Shielded composition, delivered marker and exact suffix |
| `RelayBoard`, `RelaySum` | Finite board, local wiring, raw answer positions and binary addition |
| `RelayStream`, `RelayOnline` | Direct infinite stream, clipped finite replay and single initial carry site |

From the repository root, run

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_relay 10011111 01100001
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_relay 10 11 --shield
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_twenty_three_crystal_relay.py
```

The first example reads `100000000` on a 1,528-cell seed.
The second reads `101`. Both sample a single trajectory with the
fast orbit runner when available. The tests also exercise the edited
cases separately and check that the receiver exposes arbitrary
continuation data unchanged.
