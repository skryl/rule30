# A NAND outside the original register

Place three raw bits v, u and w at sites 2, 172 and 173. Let Rule 30
run. The [same pair of stationary detectors](../echo/README.md) reports
**NAND(v, u OR w)** on the first hit. Set w to zero for a two-input
NAND. Neither the initial inputs nor the intermediate comparisons
can be distinguished anywhere at or to the left of site 32 throughout
ticks 144 to 279. During that interval site 73 holds v, then site 51
holds the result.

## Three physical latches

| Tick | Site | Ordinary run | Separate comparison |
| ---: | ---: | --- | --- |
| 7 | 166 | u OR w | Supply q |
| 163 | 73 | v | Supply a |
| 274 | 51 | NAND(v, u OR w) | NAND(a,q) arrives here. Supply b. |
| First hit | −6 through 8 | NAND(v, u OR w) | b |

Every comparison changes just the stated site on the stated tick,
leaving the rest of that row untouched. The three choices are
independent. Keeping the existing value at all three latches exactly
recovers the unedited orbit. The theorem covers every input and all
64 comparison runs.

The first hit is at tick 437, 485 or 613 in the ordinary run. It can be
as early as 429 or as late as 773 in a comparison. No timing patch
is needed. The first selected command marks the answer continuously
by one of these two patterns, in increasing site order.

| Word | Result |
| --- | ---: |
| 001010100111000 | 0 |
| 001010100011110 | 1 |

After a hit at tick t the result reappears at site 2 on tick t+3,
then on sites 1 and 2 at t+7. It goes into both inputs of the next
ordinary NAND. The instruction gap is 8 for a one and 16 for a zero.
The register remains active afterwards. Later reports are possible.

## Replay

    python3 -m research quick_remote --run 1 0 1
    python3 -m research quick_remote --run 1 0 1 --edit 0 1 1
    python3 -m research quick_remote --check --suffix 0x3fabdfc099bdfca999

In the first run the OR gives 1 on tick 7. The near bit is 1 at site
73 on tick 163. The NAND gives 0 at site 51 on tick 274. The receiver
reports 0 on tick 613. In the second run only the OR latch changes.
The NAND gives 1, and the receiver reports 1 on tick 485.

Use the phase-four [controller](../study_return/README.md) on sites 0 and below.
Pack the right half starting at site 1 in increasing bit order.

    0x83d162f5 | (v << 1) | (1 << 164) | (u << 171) | (w << 172) | (suffix << 781)

The suffix is any natural number. The independent Python check evolves
physical cones. It checks agreement starting at site −6. Lean proves
it all the way to the left.

## Two related layouts

With the same controller, a shorter word demonstrates a return through
two sites that began beyond its entire nonzero support. The initial word
without an extra suffix has just 32 bits.

    0x83d162f5 | (v << 1) | (suffix << 757)

Site 55 holds v on tick 168, then site 47 holds it on tick 248. The
first hit returns v at tick 533 for zero or 485 for one. Replacing the
first remote bit by a makes the second equal a. Replacing the second
by b makes the first report b. All eight triples (v,a,b) have distinct
first-hit dates. All sites through 32 agree across these choices on
ticks 144 through 279. The word can also arise from a prior instruction.
Start with `0x8065de | (suffix << 765)`. The selected command at tick 5
reports 1. Its site-2 latch on tick 8 starts the return with v equal to
1, or either bit in the one-cell comparison.

A second layout uses the same sender and a different receiving site.
Here m is a program bit and u is a raw input.

    0x83d162f5 | (v << 1) | ((1874*m) << 112) | (u << 155) | (suffix << 725)

Site 55 holds v at tick 168. Site 35 at tick 275 and the first stationary
report both give v OR u for m equal to zero, or NOT v for m equal to
one. Both single-site comparisons work. All sites through 32 agree
across both programs, data and latch choices on ticks 144 through 277.

## Scope and verification

These are finite calculations with exact physical feedback on their
return. They leave open how to repeat the remote computation for an
unbounded number of steps and how to identify a final halt.

    lake build Rule30.QuickFarNandLayout Rule30.QuickRemoteLayout

The namespace is `Rule30.Quick.Dispatch.Feed.Relay`.

| Lean module | Main checks |
| --- | --- |
| QuickRelayRun, QuickRelayPhase | Arbitrary ticks, the changed site, realignment and preservation of the low region |
| QuickRelayData, QuickRelay, QuickRelayLayout | The 32-bit return line, comparison dates, entry from a prior tag |
| QuickRemoteData, QuickRemote, QuickRemoteLayout | The two OR and NOT programs and their remote operation |
| QuickFarNandData | The three raw inputs, three independent latch choices and all arrival dates |
| QuickFarNand | `Far.Loaded.first` excludes every earlier tag. `Far.Loaded.natural` recovers ordinary evolution. |
| QuickFarNandLayout | `Far.computer`, `Far.nand_bit` and `Far.independent` give the physical result and agreement interval |
