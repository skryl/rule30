# Two live appends wait behind an arbitrary input stream

For the fixed cyclic tag program **(01, 1, ε)**, start with two
bits a and b followed by any number of three-bit blocks d00.
Each d can be chosen independently. Set a and b at initial
Rule 30 sites **73 and 78**. The first rule appends 01 on a one.
The second appends 1 on a one. These writes go **behind every
original block**. A stationary register carries both choices
until the older symbols have passed.

[Bridge.experiment](../../../Rule30/HiddenTileHollyBridgeSimulation.lean)
proves a positive-duration `Simulation` on this input family.
Each source step takes 69,537 ordinary ticks after a 156-tick
startup. The detector watches the same [fixed spatial word](../holly_six/README.md)
on every tick, independently of all bits and lengths.

## When the generated data come back

With n blocks the original tape lasts L = 2 + 3n turns.
The [source proof](../../../Rule30/HiddenTileHollyBridgeSource.lean)
gives these trajectories starting on turn L.

| Initial pair | Generated tape when all old symbols are gone | Later tapes | First empty turn |
| --- | --- | --- | --- |
| 00 | ε | ε forever | L |
| 01 | 1 | ε forever | L + 1 |
| 10 | 01 | 1 → 01 → 1 → ε | L + 4 |
| 11 | 011 | 11 → 101 → 011, repeating forever | Never |

On every empty turn k and only on those turns, the spatial
word occurs at 1,121 + 69,537k. Site −850 misses its high 326
ticks later. On 11 the clock repeats every 208,611 ticks from
the end of the original tape onward. The later turns keep
deleting and appending actual data on that same orbit.

## Where all three bits meet

At the start of turn k the register occupies sites 4, 6 and 7.
Site 6 reads a on turn zero and b on turn one. Site 7 on turn
one holds the first decision. At turn L the register gives the
whole generated tape in the [usual Holly encoding](../holly_six/README.md).
[At.delayed](../../../Rule30/HiddenTileHollyBridgeRead.lean) identifies
that tape with the two choices made by the earlier physical
reads. Each subsequent head is the complement of site 4.

Block j starts on turn k = 2 + 3j, with j counted from zero.
At tick 156 + 69,537k + 64,389 one can read **d, b and a** in
that order at sites **2380, 2382 and 2383**. All eight patterns
occur. The block bit d is an older symbol under the empty rule,
so consuming it does not append anything. The two following
zeros cannot append anything either. The register carries both
older decisions through each of these crossings.
[At.head](../../../Rule30/HiddenTileHollyBridgeRead.lean) gives a scheduled
external readout of every source head. The alarm itself needs
neither the schedule nor this readout.

## One change during the wait

In a separate diagnostic run, start from 11. Thirteen ticks
after any crossing, **flip site 2375 once**. Its value immediately
before the flip is d. The same one-cell edit has two outcomes.

| Old d | Changed suffix | First empty turn | First missing high with n = 1 |
| --- | --- | --- | --- |
| 0 | Keep only the second write, 1 | L + 1 | 418,669 |
| 1 | Keep only the first write, 01 | L + 4 | 627,280 |

[Cut](../../../Rule30/HiddenTileHollyBridgeCut.lean) checks the short
conversion using the next 13 ticks. [Shadow](../../../Rule30/HiddenTileHollyBridgeShadow.lean)
proves that the rest of the turn recovers the same western control
and leaves the detector strip unchanged. The [new register](../../../Rule30/HiddenTileHollyBridgeChange.lean)
then follows the indicated alternative through all remaining
blocks and cyclic returns. [Bridge.switched](../../../Rule30/HiddenTileHollyBridgePulse.lean)
compares the two site −850 columns at **every tick**. They differ
only at the missing highs, starting exactly on the date above
and repeating every turn. No edits occur in the ordinary runs.

## Scope and replay

The number of independently supplied older blocks is unbounded.
The number of live write decisions held behind them is two.
Each d enters through its own table in the [controller](../../../Rule30/HiddenTileHollyBridgeFlow.lean).
After the old blocks only the three ordinary cyclic tables
repeat. The construction never precomputes the two writes or
their eventual results.

For each fixed block list the four inputs share both periodic
exteriors and differ only at the two initial sites. The proof
allows the western exterior to depend on the block list. It does
not establish a common exterior across all lists or a queue with
an unbounded number of independently writable slots.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_bridge 11 0 --turns 7
python3 -m research hidden_tile_holly_bridge 11 0 --turns 7 --flip 0
python3 -m research hidden_tile_holly_bridge 11 1 --turns 10 --flip 0
HOLLY_BRIDGE_FULL=1 python3 -m unittest discover -s tests -p test_hidden_tile_holly_bridge.py -v
lake build Rule30.HiddenTileHollyBridgePulse
~~~

The [replay](hidden_tile_holly_bridge.py) uses a finite prefix of
the control stream. It checks the registers, each reached crossing,
the launch words and all complete vertical windows in the sampled
column. The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_bridge.py) also
compare edited and unedited columns through the first loss.
The Lean proof covers the infinite run.
