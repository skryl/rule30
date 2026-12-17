# A six-tick return at one physical cell

The [returning control](../knock/README.md) can now be read at
**one stationary site per trial**. Wait for that cell's first high.
Accept if the six bits starting there are `110010` or `110111`.
The read circuit needs no countdown, arrival parity or second site.

**The remaining synchronization problem is external.** A trial starts
at a genuine challenge from the queue. Its site depends on that
challenge and stays fixed throughout the trial. Occurrences on the
rest of the spacetime diagram do not carry this guarantee. In fact a
lone advancing front also makes the accepted word. This is a causal
response on the live orbit, with no full autonomous halt detector yet.

## Where the word comes from

In the raw challenge row let s be the source and r the data tap on
its left. Their distance D is at least 4. The source is high and the
interior is zero. At a qualified launch the tap is high for either
ordinary packet and for empty. With a returning flag, r and r−1
are both low.

Put F = floor(D/2)−2 and observe site s−F, translated to the physical
row at challenge time. A westbound front first reaches it at delay F.
With zeros to the left of the source, the first six bits are always
`110a1a`, for either possible value of a. This follows by advancing
six neighboring diagonals directly with Rule 30. It holds for
**every** right context, including an arbitrary program header.

A high at the data tap changes its first possible affected sample.
The delay D−F is F+4 for even D and F+5 for odd D. Earlier samples
already determine both final bits, so the altered sequence fails.
Two lows at the tap and its western neighbor leave all six samples
intact. This handles both parities with the same test.

## Guarantees and limitations

At the 805th winning strobe (shortest challenge) of packet m, the
tap is at address 12m+1. The leading silence is at least 6m ticks.
Arming at **any** offset from 0 to 6m at that same physical site
preserves the verdict. Longer train challenges also work.

* The first marked one at source step i with v behind it gives the
  first accepting trial at packet i+1+length(v), after prior survivors
  are processed.
* A source mark occurs iff a genuine packet trial accepts. In that case
  arbitrarily late trials accept.
* A diagnostic flip on the tap's right-moving ray, anywhere from
  initialization up to and including its arrival, vetoes a positive
  result at the original site. All positive trials use untouched Rule 30.

[Word](../../../Rule30/CopperGuardWord.lean) proves the fresh-front signature.
[Single](../../../Rule30/CopperGuardSingle.lean) proves the arrival test.
[Station](../../../Rule30/CopperGuardStation.lean) connects the physical site
to packet arrivals. [Solo](../../../Rule30/CopperGuardSolo.lean) proves the
equivalence and diagnostic veto. [Flexible](../../../Rule30/CopperGuardFlexible.lean)
proves the arming window.

## Independent finite replay

Run `python3 -m research copper_guard_single` with `orbit_fast` built. These
compact-panel trials have separate launch ages on the same `11` seed
and use no program header. They test the physical response only.

| D | Empty | 0010 | 0011 | 1110 |
| ---: | --- | --- | --- | --- |
| 13 | 110011 | 110011 | 110011 | 110010 |
| 14 | 110101 | 110101 | 110101 | 110111 |
| 22 | 110100 | 110101 | 110101 | 110111 |
| 23 | 110110 | 110110 | 110110 | 110111 |

[Tests](../../../tests/python/copper_guard/test_copper_guard_single.py) also check direct finite
cones with distances 4 through 19 and every five-bit right context.
The native runner samples the intervention tick before applying its
flip, so the replay stops one tick short of flipping the observed
sample itself.
