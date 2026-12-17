# A computed number selects a memory word

Give Rule 30 two length-n binary vectors and an independent array of n+1 bits. It counts the positions where both vectors have a 1. **That count selects the array bit brought to the stationary detector.** For instance, vectors 101 and 111 have two joint ones. With data 0010, the selected bit is 1 at index two. With data 0000, the very same calculation selects 0.

The two vectors occupy disjoint sets of sites and neither is used to lay out the array. The new step beyond [first-match selection](../memory/README.md) is to let the running time of a program choose the memory word. A [weighted packet](../../general/weighted/README.md) changes speed depending on a state written by earlier packets. No one reads the count and passes it back into the automaton.

## Replay

```sh
python3 -m research collision_dot 0010 101 111
python3 -m research collision_dot 0000 101 111
python3 -m research collision_dot 0010 101 110
python3 -m research collision_dot --check 2
```

The first two runs report at tick 53064. The third reports 156 ticks earlier and returns the bit at index one. The replay checks the entire causal cone of a stationary detector at every tick. Only after finding the result does it compare against the mathematical dot product.

## Executing a conditional delay

The [trit](../../general/packets/README.md) starts at 1. A swaps 0 and 1. B swaps 1 and 2. P acts like B with a delay of twelve ticks on input 2. The ordinary packet time is 216 ticks.

Each input pair supplies fourteen commands in execution order, `S B (B D)⁵ B S`. The two S packets depend only on the first bit, with A for 0 and B for 1. Each D depends only on the second bit, with B for 0 and P for 1. The first two commands put the first bit into the register. The pair B D restores the register and delays by twelve ticks precisely when both bits are 1. The last two commands return to state 1. The duration is 3024 ticks for an ordinary pair and 3084 for a joint 1. Thus n groups take T + 60k ticks, where T = 3024n and k is the number of joint ones.

## Turning elapsed time into an address

Memory words are [156-site tiles](../chain/README.md) with their first input fixed at 0 and their second input storing the data bit. Word zero lies at the right edge of the array. Place G blank tiles to its right, then the packet program, then the trit. The padding length G = ⌊T/20⌋ + 2 keeps the detector in quiet tape throughout the packet computation. Both exterior tails repeat B.

The trit starts at site 12 + 60G + 1540n. Each group consumes 4564 sites while the unread tape advances one site per tick. Consequently the trit reaches the tile region at site 12 + 60(G+k). Transferring across any tile moves it sixty sites to the left in 96 ticks. It first reaches site 12 after G+k transfers, at precisely **T + 96G + 156k** ticks. The complete array from index k onward survives immediately to its left.

The first occurrence of `0000100011100001` at sites 12 through 27 is the reporting event. At that moment site −110 holds the selected bit. After another 82 ticks site −20 holds the bit between neighbors 1 and 0. The next update uses it to write its complement. All observations use fixed physical sites.

## Lean guarantees

| File and theorem | Guarantee |
| --- | --- |
| [`Route.execute`](../../../Rule30/CollisionRoute.lean) | Any weighted program feeds its state and displacement directly into a quiet switch tape, preserving that entire tape. |
| [`Index.address`, `Index.tails`](../../../Rule30/CollisionIndex.lean) | Initial locations of each individual data word and the two exterior tails. |
| `Index.select`, `Index.lookup` | Any program ending in state 1 with duration T + 60k and 60k ≤ T selects array index k. No earlier event at the detector is possible. |
| [`Dot.wired`, `Dot.delay`](../../../Rule30/CollisionDot.lean) | Separate physical input packets and the accumulated delay of the dot product. |
| `Dot.select`, `Dot.lookup` | The first report, the entire unread suffix, the selected bit and its later updates. |

The trit scans the array in one direction. The result chooses which word passes the detector. Feeding a selected word back into another addressed computation remains open.
