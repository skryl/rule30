# A quadratic cost on every nonhalting two-counter input

Take a single nonhalting two-counter program and state. Use its
[actual compiled input](../../../Rule30/DoubleRelayBobbinTrackFixed.lean)
to the fixed eight-rule table. Suppose one run of the
[original five rules](../../forward_loom_bobbin/fifo/README.md)
holds the entire current eight-rule queue at each simulated command,
in any finite set of direct block formats.

**Every sufficiently long prefix of n eight-rule commands requires
at least n²/A five-rule high pops** for some fixed positive A.
[Stream.cmGlobal](../../../Rule30/BobbinLogicGlobal.lean) proves this in
Lean. The same bound applies to elapsed five-rule binary commands.
It counts commands of the compiled eight-rule tag system. There is
no conversion here from n to the number of two-counter instructions
or physical Rule 30 ticks.

The [earlier bounds](../logic_blocks/README.md) used test inputs chosen
from the full Weave language. This proof follows the compiled input
itself, with no extra probe symbols. It even applies to
[Dudenhefner's three-instruction example](../../../Rule30/TwoCM.lean)
at label zero with counters (0,y) for every y. The two-counter
machine loops there. The fixed interpreter's queue keeps expanding.

## What counts as holding the queue?

At each chosen date on the five-rule tape, list the absolute positions
of the ones in order, reducing each position modulo five. A
[format](../../../Rule30/BobbinLogicLayout.lean) has fixed left and right
words of these residues and two blocks X and Y for bits 0 and 1.
At a milestone the list is exactly

    left word   concatenate the blocks for the current tape   right word

The only distinction required is XY ≠ YX. In particular the blocks
may have unequal lengths. The [recording](../../../Rule30/BobbinLogicActual.lean)
may switch formats at every command. Its initial binary input, the
finite set of formats and every observation date can depend on this
particular run. Dates are nondecreasing and may coincide. Zero gaps
and the write phase are unrestricted.

The result is conditional. It neither constructs a recording nor
shows that all such recordings are impossible. A quadratic or slower
construction is still possible under this bound. Encodings using
other representations, such as joint encodings of many queue cells,
are outside the theorem. This is a cost bound for intrinsic queue
content. No external calculation supplies data to either machine.

## How a generated marker limits each return

A five-rule command with a high head deletes that high and appends at
most two highs. A zero head leaves the list unchanged. Thus k high
pops change the list length by at most k, retaining all old entries
beyond the first k. This [shift law](../../../Rule30/BobbinLogicShift.lean)
holds between arbitrary command cuts.

In a phase-four pass the eight-rule system reads eight-bit letters
10000000 and 01000000. The first high of each letter invokes rule 4
or 5. With P the fixed program payload, the two appendants are

| Letter | Generated bits | Weight |
|---|---|---:|
| 0 | 00100000 followed by four zeros | 1 |
| 1 | For each bit of P, 00100000 or 00010000, then four final zeros | length of P |

Every eight-bit record in this table has exactly one high. All
have the same encoded length L, even in a variable-length format.
Each generated record differs from both input letters. This remains
true after coding because commuting with a positive power of a word
implies commuting with the word itself. The
[overlap proof](../../../Rule30/BobbinLogicOverlap.lean) uses only XY ≠ YX.

After the first letter has been consumed, the first generated
record follows all the unread letters as a marker. Compare two
milestones in the same format, separated by r letters. Suppose k
high pops occurred while at least k letters remain before that marker
at the second milestone.

If k exceeds rL by d, the common unread region has period d in
residues. Apply this equality L times, moving dL residues. The
marker would equal the ordinary letter d places before it. Therefore
k ≤ rL. The total generated material then has length at most 2rL.
[Stream.charge](../../../Rule30/BobbinLogicProduction.lean) concludes
that the weight of these r letters is at most 2r.

## Why switches cannot save enough pops

Write M = length(P)+1 and let C count the formats. In a region where
every same-format comparison has the bound above, the weight of r
letters is at most 2r+CM. To see this, go to the last return to the
first format. Up to that point the weight is at most twice the
length. Pay at most M for one more letter, remove the first format,
and continue. [Stream.envelope](../../../Rule30/BobbinLogicCapacityWord.lean)
formalizes this induction. Together with [Stream.cm](../../../Rule30/BobbinLogicActual.lean)
it also gives arbitrarily late individual commands with arbitrarily
large high-pop cost.

Set T = CM+1. Reserve the last R letters of the sweep, and divide
the letters after the first and before the reserve into groups of T.
If a group costs at most R high pops, every same-format comparison
within it is valid, so it has weight at most 3T. A more expensive
group can have weight up to TM, but pays more than R pops. The
[accounting argument](../../../Rule30/BobbinLogicAccounting.lean)
and [actual interval count](../../../Rule30/BobbinLogicInterval.lean)
give, for N letters of weight W and total cost k,

    R W ≤ R (3N + (R+T+1) M) + k T M.

Choose R = floor(N/(8M)). Whenever 7N < 2W and N ≥ 8(T+1)M,
the [sweep bound](../../../Rule30/BobbinLogicQuadratic.lean) becomes

    N² ≤ 64 M² T k.

## Why the actual interpreter has these sweeps

Each live controller pass takes v framed symbols to at least 2v,
including padding. A frame contains the program payload and at most
20B more bits, where B is the compiler's address parameter. For the
old and new ungrouped words of lengths a and b the
[expansion calculation](../../../Rule30/BobbinLogicHeavy.lean) gives

    7a + 12v ≤ 4b.

The halving stage reaches a phase-four word of N letters with
2N ≤ a+1. The next ungrouped word uses a selection of its letters,
so b ≤ W. Thus 7N < 2W. These words come from the compiled
nonhalting run.

A [pass](../../../Rule30/BobbinLogicGrowth.lean) takes at most Dv
eight-rule commands for a constant D. Its next framed length is at
most 2N. At the start of each pass at most Dv commands have already
elapsed, by doubling. Choose the first pass to
[cross a size threshold](../../../Rule30/BobbinLogicCrossing.lean) q
above the initial framed length. That pass has 2N ≥ q and finishes
by command 2Dq. For every sufficiently large n take q = floor(n/(2D)).
A complete costly sweep now lies in the first n commands, with N at
least a fixed positive fraction of n. This gives the eventual
quadratic prefix bound.

## Checks

All theorem names above use the namespace
`Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream`.

```sh
lake build Rule30.BobbinLogicGlobal
python -m research.bobbin.logic_stream.bobbin_logic_stream
python -m unittest tests.python.bobbin.test_bobbin_logic_stream
```

The [finite replay](bobbin_logic_stream.py) uses short payloads and
literal cyclic-tag commands. It also computes the least cost
satisfying the same-format inequalities on a short sequence of
format labels. For example, with payload 1010 and 64 remaining true
letters, two alternating labels require at least 1,024 high pops.
Satisfying those inequalities alone need not give a physical
recording. The large fixed interpreter and the asymptotic claim are
covered by Lean.
