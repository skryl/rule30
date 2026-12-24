# A computed digit selects two programmed register updates

A [division bridge](TWIN_GATED_BUNDLE_CHAIN_DIVIDE.md) returns
the quotient in front and the complemented residue in the rear.
The same input interface can now implement arbitrary tables G and Y
on the residue. For dividend a, divisor m and incoming accumulator I,
the returned pair is

```text
r = a mod m
front = I + floor(a / m) + G[r]
rear  = Y[r]
```

Both tables are compiled without the dividend. Every possible branch
is present in the patch. The selected branch can supply the index for
another table while the full front persists.

## How selection works

Write d = m−1. A preset D decrements a positive rear and leaves the
front unchanged. On rear zero it reloads D and adds one to the front.

1. Start the selector with rear d−r. Its first zero is at slot d−r.
2. The preset at that slot skips the unused selector records and
   every earlier branch block. The rear is zero at the entry to the
   chosen block.
3. The chosen block begins with G[r] zero presets. Its last preset
   loads Y[r] plus the length of the unchosen suffix. The remaining
   records count down the suffix without changing the front.
4. The two unconditional credits from dispatch and exit are absorbed
   in the common front bias.

The operation restores the same two-register admission interface.
The widths of the branch blocks and the arity of each preset are
fixed by the program. The number of stages must be supplied in advance.

## Two physical examples

The binary table G = (0,2), Y = (1,0) has six preset words
`1, 3, 0, 0, 1, 1`. Both examples start with zero accumulator and
use the same 228,008-cell patch width and periodic tails. Direct
AVX-512 Rule 30 replay gives

| Dividend | Residue | New front | Rear pins for 0 and 1 |
|---|---|---|---|
| 1 | 1 | 2 | 1, 0 |
| 2 | 0 | 1 | 0, 1 |

The unary output begins at tick 165,703 and site 189,594. Advance both
coordinates by 15 until the first low. The two rear pins are direct
samples at (2,881, 26,641) and (1, 278) in tick and site order. As in
the divider, these early pins are encoded by the inverse preparation.
They cannot be effects of the later front read.

```sh
make orbit_fast preload_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table 1
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table 2
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_divide_table
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTableShared
```

The key Lean theorems are `Table.selected` for a digit, `Table.mapped`
after division, `Table.follow` for another selection and `Table.shared`
for both readouts on one row. The eight-entry test in the Python suite
checks the abstract preset interpreter. The direct physical examples
are binary. The Lean proof permits arbitrary finite tables.
