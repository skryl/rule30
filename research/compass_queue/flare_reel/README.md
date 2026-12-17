# Reel · independent generated bits and a single stationary alarm

For any positive n, each of n input pairs can independently be 10 or 01. The first pass of the ordinary cyclic tag program **(00, 01)** writes n new pairs. Every generated data bit can be read from its own Rule 30 cell. On the second pass, each generated one produces a live pair that will regenerate forever.

**Watch site 2 on every tick for 00.** The first 00 ends on the first empty contact. It never appears if any generated one survives. This detector needs no input, width, counter or queue reader.

A separate controlled experiment starts with all input pairs 10. After every input symbol is gone, a single simultaneous edit can set **any subset** of the pending generated data bits. A nonempty edit also stops the alarm that was already in flight.

## What the tag program does

Let v be a vector of n bits. Use 10 for each zero and 01 for each one. At each command remove the head and alternate the phase. A one writes the current appendant, either 00 or 01. A zero writes nothing.

* At command 2n, all initial symbols are gone. The new tape contains the pairs 0vᵢ in order.
* At command 4n, the tape is 01 repeated once per one in v. If v was all zeros, this is the first empty tape. Otherwise those pairs circulate and regenerate indefinitely.

For example v = 011 gives the input 100101. Command 6 has tape 000101. Command 12 has tape 0101.

The [source proof](../../../Rule30/CompassQueueFlareReelSource.lean) derives both passes and the infinite continuation. Every one of the 2ⁿ vectors is allowed.

## Physical layout and alarm

Let S = 286(2n+1), K = (2n+1)n and D = 50+572K. Start from the [Flare](../flare/README.md) background B[38+x] of period 143. Set the fixed cell at 26+286K to zero. For each i from zero through n−1, copy vᵢ to **128+Si**. All other cells are shared at each width. The [encoder](../../../Rule30/CompassQueueFlareReelCode.lean) does no tag evaluation or search for a one.

The fixed eastern cell starts the signal. With no high slot, the first missing high in the site-2 rhythm 01111011111 occurs at D. A high in the leftmost occupied slot creates a [stationary shield](../../../Rule30/CompassQueueFlareReelShield.lean), even with arbitrary other slots to its east. That shield protects the site-2 rhythm forever.

## Reading data on one orbit

Read the first 2n pairs of commands at ticks 143p+11 and 143p+22 for pair index p beginning at zero. Site 2 is low at every such contact. At tick t, tap each data ray at 128+Si+t. On the first contact these are the complements of the stored bits. On the second they are the literal bits. This holds [simultaneously for all slots](../../../Rule30/CompassQueueFlareReelRay.lean) throughout both passes.

The actual head is always a [single raw cell](../../../Rule30/CompassQueueFlareReelHeads.lean).

| Commands | First contact | Second contact |
| --- | --- | --- |
| Original pairs, p < n | Moving tap p | Moving tap p |
| Generated pairs, n ≤ p < 2n | Site 2 | Moving tap p−n |
| Productive continuation | Site 9 | Site 9 |

Allow a long gap after the second pass. Command 4n is assigned to tick D. A continuing loop reads at D+11a and D+11a+1 for each nonnegative a. The [external tape reader](../../../Rule30/CompassQueueFlareReelReader.lean) uses the width and command number. During the two passes it reconstructs the whole tape from a single current row using a direct formula. For the continuing loop it remembers how many slots were high at the last generated read.

## Testing a later write

Start from the all-zero vector. After the original symbols and d generated pairs have been consumed, choose any vector with its first d entries zero. For each chosen high index i, flip one site 128+Si+t on tick t = 143(n+d). There are no other edits. The [intervention proof](../../../Rule30/CompassQueueFlareReelResult.lean) covers every d from zero to n−1. The edited tape differs only at the chosen pending data symbols. All other decoded steps follow the ordinary tag rules and the same physical alarm law holds.

With n = 3 and d = 1, the remaining generated tape would be 0000. Flip sites 2702 and 4704 at tick 572. The next read gives 0101. Both ones are read, the loop continues and the site-2 clock stays quiet forever. Without those edits the first 00 ends at tick 12062.

## Limits

The autonomous family starts its shields at initialization. The later write is supplied externally and only sets zeros to ones. The storage spacing and the final wait grow with n, giving quadratic support and alarm time. After two passes the queue has only a count of identical live pairs. The result does not give unrestricted autonomous rewrites or a general halt signal.

```sh
make orbit_fast
python -m research compass_queue_flare_reel 011
python -m research compass_queue_flare_reel 011 --after 1
python -m research compass_queue_flare_reel 000
python -m unittest discover -s tests -p test_compass_queue_flare_reel.py
lake build Rule30.CompassQueueFlareReelResult
```
