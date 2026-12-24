# Finite initial data can join returning CNOT chains

At one right-moving address, choose **any finite interval of launch
ticks**. A finite patch of initial cells makes all the [transfer
chains](BANK_VOTE_FLOW.md) starting there reach one later layer at
the same site on the same tick. From then on they take the same
physical path and use the same operands and guard at every gate,
forever. The construction works with any strict eastern continuation
containing a permanently high right-moving ray.

For the [recurring depth writes](BANK_VOTE_DEPTH.md) the address
can be arbitrarily deep. Pick any finite number of successive visits.
A single finite input merges the chains from these visits. Before
the merger, the earliest chain can execute any finite word of
immediate or delayed transfers. After the merger, all the chains
execute a second such word. The same fixed input gives infinitely
many repetitions of this experiment.

[Merger](../../../Rule30/CouplerStripeFlowMergeFinite.lean) ·
[Permanent common path](../../../Rule30/CouplerStripeFlowMergePath.lean) ·
[Two timing programs](../../../Rule30/CouplerStripeFlowMergeProgram.lean) ·
[Repeated depth writes](../../../Rule30/CouplerStripeFlowMergeSeries.lean) ·
[Replay](coupler_stripe_flow_merge.py)

## Which paths are joined?

Number cells in a frame that moves east one site per tick. At site
i the guard is i + 1. A high guard makes the cursor follow the
current source east. A low guard transfers its XOR with the next
operand to site i − 1 in the moving frame. This is the same physical
site one tick later.

The entrance date at layer n depends only on the initial sites at
or east of i − n + 2. In particular, the next guard can still be
chosen without changing any entrance dates at that layer. The next
date is one tick after the first guard zero. The [beacon](../../../Rule30/CouplerStripeSelectBankVoteFlowBound.lean)
ensures this zero exists. Starting later can never give an earlier
exit. It suffices to synchronize the first and last starts in the
interval, since all intermediate dates are trapped between them.
Any finite initial sequence of gates can be protected by starting
the construction at a deeper layer.

## Forcing the gap to shrink

Suppose no western extension shortens a positive gap g. [Set the
guards](../../../Rule30/CouplerStripeFlowMergeColumn.lean) on the
later path to exit immediately forever. The earlier path must
[do the same](../../../Rule30/CouplerStripeFlowMergeGap.lean).
This temporary infinite preparation is used in a contradiction.
Both physical guard columns stay low. The permanent high on the
far eastern ray forces an adjacent high on the right of the later
column. Left permutivity then forces an [alternating half-line](../../../Rule30/CouplerStripeFlowMergeSteady.lean)
reaching both columns. Their separation g must be even.

Reverse the initial bit on a later guard ray and resume immediate
exits on the following layers. Both paths [wait one tick](../../../Rule30/CouplerStripeFlowMergePulse.lean).
Then each has a permanently low physical column one site farther
east. The bit just west of either pulse has to be the complement
of the bit two sites east one tick later. [Compare two choices](../../../Rule30/CouplerStripeFlowMergeShadow.lean)
for the pulse date. The first two changed rays cross the same
stationary strip, so the original bit two sites east of the later
pulse must be constant. It has a high western neighbor, so it
must stay low. We can therefore choose [paired pulses](../../../Rule30/CouplerStripeFlowMergeEdge.lean)
with 1010 to the right of each changed cell.

Two ticks after either pulse the western half-line has the opposite
alternating phase. [Inverting two ticks](../../../Rule30/CouplerStripeFlowMergeWord.lean)
puts the first break in that phase five sites west of the pulse.
The ten bits there, in increasing physical order, are 1000111010.
The [inverse boundary theorem](../../../Rule30/CouplerStripeGate.lean)
requires the breaks to be 4g sites apart. Their actual separation
is g. This [contradiction](../../../Rule30/CouplerStripeFlowMergeShorten.lean)
gives a smaller gap after finitely many gates. Induct on the gap
and keep only the finitely many initial cells through the last
guard used. The untouched initial cells farther west are available
for a common continuation.

## Try the small examples

In the [path simulator](https://rule30.computer/#proof?lab=join)
choose four or eight launches and switch the western patch on and
off. Each path starts at site t − 7 on its launch tick t. A high
guard moves the cursor right. A low guard completes a transfer in
place. Once two paths meet they read the same cells at every
subsequent tick.

| Launch ticks | Patch from site −8 westward | First meeting of all paths | First shared transfer completed |
| --- | --- | --- | --- |
| 12–15 | `11001111` | tick 26 | tick 27 at site 10 |
| 20–27 | `11101110011111010110110000` | tick 60 | tick 61 at site 26 |

Both rows start with the low bit of `0xde2d3d3b` at site 0
and its remaining bits to the east. All unlisted sites start
low. [Independent tests](../../../tests/site/test_join_lab.mjs)
recompute the backward light cones for each displayed step.
The small examples illustrate path merging. The full-depth
experiments below start with actual replies from the register.

## Independent replay

The two examples start with `0xde2d3d3b` at sites 0 to 31, low
bit first, zeros outside, and a block of bits strictly west of
the source. The block is found by a packed time-column search.
A separate forward computation proposes observation windows.
The native runner evolves the initial row without interventions.
Its raw windows verify every source, guard decision and target
through the meeting and another 2,048 ticks. Each chain takes
the indicated number of transfers to reach the meeting.

| Depth | Scan starts | First gate ticks | Written bits | Transfers | Meeting tick | Physical site | Further transfers |
|---|---|---|---|---|---|---|---|
| 5 | 4096, 12288 | 4102, 12294 | 0, 1 | 14172 | 27263 | 13086 | 1303 |
| 7 | 8192, 24576, 40960 | 8199, 24583, 40967 | 0, 0, 0 | 57624 | 101927 | 44296 | 1320 |

The first patch uses 14,170 sites and the second uses 57,622.
Their sizes and timings are examples. The search heuristic has
a finite budget. The existence proof also gives a terminating
search by enumerating finite blocks in increasing length and
checking equality of the two entrance dates.

```sh
lake build Rule30.CouplerStripeFlowMergeSeries
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_flow_merge
python3 -m research.coupler.stripe_select.coupler_stripe_flow_merge --full
```

## Scope

The launch dates refer to different visits on **one trajectory**.
The proof gives no merger between computations on distinct input
rows. The initial patch depends on the chosen interval. Repetition
comes from a [return of the finite eastern block](../../../Rule30/CouplerStripeFlowMergeCycle.lean).
All chains in one group share their entire future. Different
groups can have different futures. No identification of logical
data across an unbounded computation is implied.
