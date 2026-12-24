# Every higher controller responds to one changed input

Load an arbitrary word into the [moving registers](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md).
Change one initial input cell. **At every subsequently generated
rank**, the two trajectories repeatedly write different answers
to equal old targets. Those answers select opposite kinds of
operation at the adjacent memory on the following tick.

The result strengthens [the first two ranks](CARRY.md). It holds
for any two distinct loaded words of the same length and for
opposite results of an actual comparison. No one selects the
instructions during the run.

## Exact observation

A moving address `j` denotes Rule 30 site `j−t` at ordinary tick
`t`. The loaded word consists of `n` lower bits and one result at
rank `n`. Let `m ≥ n` and `P = 4 × 2^m`. Each orbit grows its
own rank-`m` tap at address `k`. We compare each tap's own target
`R`, eight sites farther east at `k+8`. The two addresses can differ.

Compare equal elapsed times from each load. After the explicit
[setup bound](../../../Rule30/CouplerStripeQuartetSignalLift.lean),
every window of `2P` ticks contains both a split and a merge if
the inputs differ. At a split the old target bits agree, the two
issued commands differ and the new targets disagree. One new bit
selects a constant overwrite at `k+9`, the other an invertible
operation on the previous memory. Both memories undergo the
selected operations. At a merge unequal old target bits become
equal.

Conversely, a single period of raw target bits, or a single period
of their consecutive XOR changes, identifies the input word **and
the moving address of the sampled tap**. This requires the rank,
relative sampling date and access to the appropriate target.
Consecutive changes use one extra sample or the known return.

## Why one bit is enough

1. At a settled tap the drive `Q` alternates after `P` ticks and
   has a permanently low western neighbor. Its six downstream
   sites `k+3..k+8` evolve from their current six bits and one
   drive bit. Only the last of the six is observed.
2. Pair each six-bit snapshot with the one half a period later.
   These snapshots receive complementary input bits. Exchange
   their order after every step. Since `P` is even, after `P`
   steps the frame is the original frame with the two halves
   exchanged.
3. The [finite certificate](../../../Rule30/CouplerStripeQuartetSignalModel.lean)
   accounts for all 4,096 frames. A strictly decreasing count
   excludes transient frames from periodic orbits. The remaining
   279 use 171 labels. Each label determines its paired observations,
   the label after exchanging its halves, and **different** next
   labels for the two possible drive bits.
4. Compare two labeled frame streams under the hypothesis that
   their target XOR stays constant. A second rank on ordered
   label pairs is nondecreasing for each compatible transition.
   It must return after a period, so it stays constant. The kernel
   checks that two unequal labels would give a different rank
   upon exchanging both halves. The two label streams therefore
   agree, which forces the incoming drive bits to agree.
5. The two known adjacent time histories `0,Q` determine the
   histories farther west. In the moving frame the [local inverse](../../../Rule30/CouplerStripeQuartetSignalWest.lean)
   is `x[j−2,t] = x[j,t+1] XOR (x[j−1,t] OR x[j,t])`.
   Aligned drive histories at different addresses would align
   one loaded tap with a site strictly to its west in the other
   execution. The tap flips after `4 × 2^n` ticks while every
   site to its west repeats. This contradiction fixes the address.
   Periodicity then recovers the loaded word.

The [Lean endpoints](../../../Rule30/CouplerStripeQuartetSignalResult.lean)
are `Signal.distinguish`, `recover`, `every`, `onePin` and
`decisions` under `Rule30.WriteChain.Quartet`. The
[table generator](coupler_stripe_quartet_signal_table.py) suggests
labels and ranks. Lean independently checks both input transitions
on all frames and all 29,241 pairs of labels. The proof concerns
unbounded time and every generated rank.

## Replay

The [independent readout](coupler_stripe_quartet_signal.py) keeps
possible labeled transitions for a half-period, then requires that
the last label be the exchanged first label. It walks west through
the reconstructed histories until both neighbors repeat at the
loaded half-period. This gives the distance back to the load.
It then reads the lower bits at their initial phase.

For example, use one prepared bit A and one physical comparison
B. Load ranks zero and one at tick 2,331. Sample the third
controller from tick 433,269. The decoder gets the traces, loaded
rank and elapsed time. It recovers target address 214132 and the
two inputs from each trace and again from its changes alone.

| A | B | 32 raw target bits |
|---|---|---|
| 0 | 0 | 01000100010111100000111000010100 |
| 0 | 1 | 01011110000011100001010001000100 |
| 1 | 0 | 01000101111000001110000101000100 |
| 1 | 1 | 01000100010001011110000011100001 |

These concrete dates use the [finite guard search](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankRelay.md)
and native forward replay. They are separate from the conservative
general Lean setup bound.

```sh
lake build Rule30.CouplerStripeQuartetSignalResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_quartet_signal
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet_signal
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet_signal --rank 2 --compare
```

The final command is the longer four-row replay. It uses the
native runner and samples unmodified trajectories. The decoder
is external and needs work growing with the period and distance.
The physical writes proceed without it. These results establish
persistent input dependence. They do not establish general access
to writable storage or a universal instruction cycle.
