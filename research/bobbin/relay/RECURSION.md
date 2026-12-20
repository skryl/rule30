# A generated result controls the next block indefinitely

A Rule 30 row with fixed periodic exteriors can run a repeating
one-bit program forever. Each block operates on the previous result.
The result appears as a single physical bit and sets up the same
interface for the following block. The supply of future instructions
depends only on the program.

The program does not grow its writable memory. The readouts lie on
moving sites at prescribed dates. This is a finite-state controller.
A five-rule cyclic tag simulation and a stationary halt alarm remain
open.

## Direct replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rec --long
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rec.py
lake build Rule30.BobbinRelayRecMini
```

The small [nine-cell version](../../../Rule30/BobbinRelayRecMini.lean)
negates its previous result. Put the input at site 0. The next 127
sites to the west carry the bits of 0x24adaa2aeacb1c79d39843de94b5c59e
starting with the low bit. Continue west with the 57 bits of
0x1246dd1983405fd repeating. All sites east of 0 are zero.

For the longer direct replay, let T = 524287. Read at ticks
T, 2T, 3T, 4T, 5T. At the respective ticks t, the sites are
t−5, t−14, t−23, t−32, t−41. These are shorter returns checked
by direct simulation. The theorem uses a separate general schedule.

| Input | Ordinary | Change first result just after reading it | Change third result instead |
| --- | --- | --- | --- |
| 0 | 10101 | 11010 | 10110 |
| 1 | 01010 | 00101 | 01001 |

The two altered columns are separate copies. The corresponding
ordinary row runs untouched. The script also checks a six-operation
program via the equivalent inverse scans.

## How a result passes to the next block

Number rays i westward, so ray i is site t−i at tick t. On a row
blank east of zero the forward update G is

```
G(x)[i] = x[i] XOR (x[i−1] OR x[i−2]).
```

Missing inputs are zero. On the first d rays, 2ᵈ ticks restore the
entire prefix. Therefore at tick 2ᵈ−j the first d sites are what j
inverse scans would produce. All dynamics are forward Rule 30.
Each inverse scan steps through x starting at ray 0 with a cold
carry. This is the [usual inverse table](../../general/ring_scan/README.md).

| Entering carry | On 0 | On 1 |
| --- | --- | --- |
| Cold | Cold | Hot |
| Warm | Hot | Cold |
| Hot | Hot | Warm |

Emit 1 if the new state is hot. A block starts with a cold or hot
carry encoding q. It performs any finite list of instructions and
then encounters these 17 sites, shown in increasing ray order.

```
0110011000 0010011
         ↑
     result site
```

At offset 9 the scan writes the result of the block. The first
scan leaves the adapter cold. The **second** scan of that region
arrives with some carry that may depend on earlier instructions.
For all three possibilities, it leaves with the result in its
carry. If only the marked site is replaced by v, it leaves with v.
[Joint](../../../Rule30/BobbinRelayRecJoint.lean) proves this complete
truth table and the exact state of the remaining tape.

The next block must also find intact instructions. Let W be its
desired stock. Put G(W) after the adapter. Since the exiting first
carry is cold, the first scan recovers W exactly. The second scan
then enters W with the transferred result. This gives an identical
interface for every step.

## The instruction stream and its exterior

An instruction takes eight rays in the unpacked block, with a literal
argument at offset 2. Write its mask from the low bit first.

| Operation on q and the argument | Mask |
| --- | --- |
| AND | 0x68 |
| NAND | 0x08 |
| OR | 0x00 |
| NOR | 0x30 |
| XOR | 0x1b |
| XNOR | 0x03 |

A supplied program is a sequence of finite blocks. To compute any
finite prefix of the initial stock it suffices to pack finitely many
blocks, working backward. Take the next stock, apply G, then prepend
the current block and its adapter. A fixed point supplies a repeating
block. A k-block cycle of total length L gives a spatial recurrence
with at most L+2k bits of memory. Thus the stock eventually repeats
with preperiod plus period at most 2^(L+2k).

Changing any finite number of blocks while keeping their lengths
changes only a finite patch. The nested packing can spread a changed
instruction over several initial sites. The two input operands enter
only once, separately from all that packing.

* [Code](../../../Rule30/BobbinRelayRecCode.lean) composes the six operations.
* [Stock](../../../Rule30/BobbinRelayRecStock.lean) constructs the infinite
  stock and proves the finite patch bound.
* [Periodic](../../../Rule30/BobbinRelayRecPeriodic.lean) proves the fixed
  exteriors and quantitative repeat bound.

## Exact timing and causal tests

The [AND header](SHADOW.md) occupies rays 0 through 29. At tick four,
site zero holds the AND of the two literal inputs. Set p₀ = 30 and
pⱼ₊₁ = pⱼ + 8·length(block j) + 17. Block j writes to ray
pⱼ₊₁−8 at tick 2^(pⱼ₊₂)−(j+1). Those dates increase strictly and
ignore the operand values.

[Run](../../../Rule30/BobbinRelayRecRun.lean) and
[Time](../../../Rule30/BobbinRelayRecTime.lean) establish every step
on the same orbit. Two different diagnostic claims are useful.

1. Replace only site zero on tick four. [Control](../../../Rule30/BobbinRelayRecControl.lean)
   proves that every later block, forever, uses the replacement as the
   initial state. For a repeated XOR with 1, this reverses all future
   outputs.
2. Replace any later block result at its scheduled site and tick.
   [Physical](../../../Rule30/BobbinRelayRecPhysical.lean) proves the
   next block uses the replacement at the next scheduled readout.
   Choosing a sufficiently large return at the time of the edit extends
   the test through any prescribed finite number of later blocks.
   There is no infinite-horizon claim for this second type of edit.

This timing avoids the cancellation in the simpler
[two-layer transfer](../../../Rule30/BobbinRelayShadowTransport.lean).
That earlier layout returns the same first-layer prefix after the
second layer, canceling a change on the other rays. Here each
successive block advances the scan depth.

The [five-state version](RAIL.md) carries all 120 register permutations
across a shared program with one-bit instructions.
