# Finding a physical write without its address

Two neighboring bits u and z can be prepared at arbitrarily
large depth. One fixed passive procedure reports exactly once
when **u = 1 and z = 0**. On all three other inputs it stays
silent forever. Encoding the second operand in negative polarity
gives AND.

The report corresponds to a [real target flip](../../../Rule30/CouplerStripeRiseSeekPhysical.lean)
at a NAND pulse with the eastern input low. The target and the
two inputs all recur on the same orbit. The observer receives no
address, rank, phase, payload size or deadline.

[Construction](../../../Rule30/CouplerStripeRiseSeekResult.lean) ·
[Single comparison](../../../Rule30/CouplerStripeRiseSeekSingle.lean) ·
[Native replay](coupler_stripe_rise_seek.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_seek.py)

## Input

Use the [alternating NAND and OR gate](BANK_VOTE_RELAY.md) with
initial target zero and blanks farther west. For a second layout
supporting data, set a single fixed high in a later skipped
marker position. Any finite binary payload may go farther west.
Use the same phase, guard and payload for all four inputs. The
guard prevents a payload bit from being mistaken for the first
input on 00.

```text
west                                                         east
… arbitrary data  1  0 … 0   0     z     u    …  phase and seed  …
                guard      target
```

The input bits are literal cells. The computation has no later
edits. The guard and payload are optional together.

## Fixed observation schedule

The origin at tick t is site t. Read the complement of site 0
at time zero as e. For n = 0, 1, 2, … use L = 131,072 × 2ⁿ.

1. Launch the first probe at 41L − e. As in the [serial detector](BANK_VOTE_PAIR.md),
   its first miss after k steps leaves a mark at moving depth 2k
   with a single orientation bit a. Its marker depth is 2k − a.
2. At 60L − e send the second probe to that same mark. Report
   if its own marker is **exactly one cell shallower**. This is
   the only reporting condition.
3. Continue with doubled L only when the second marker is deeper.
   Otherwise end the observation.

Neither probe ever edits a cell. The second only needs its live
bit and one previous comparison. For a = 0 test a tie at the
current pair with orientation 1. For a = 1 test a tie at the
preceding pair with orientation 0. This works because the adjacent
shallower position is at depth 2(k − a) − (1 − a).
[Lean checks the two orientations](../../../Rule30/CouplerStripeRiseSeekProbe.lean).

A serial implementation can retire silently if the first return
has not arrived strictly before launch two. Every successful or
continuing comparison returns in time. On continuation the
second reply arrives less than 19L after launch two. There are
22L available until the next round. The [clock construction](../../../Rule30/CouplerStripeRisePairMotion.lean)
doubles L in the final two beats. It uses a fixed number of
moving heads with **unbounded separation** and speeds up to two
cells per tick. As a mathematical test, each comparison may also
be made independently. Removing the earlier verdicts and the
time check preserves the exact report.

## Why no other round can report

After a common warmup of 131,072 − e ticks compare the row
with the ordinary seed after 131,072 ticks. This reference is
used in the proof only. Let r be the first difference working
westward. The seed has a different marker position for each
rank n. The two probes are 19L ticks apart. This odd multiple
of L fixes the shallower marker whenever they differ.

* If the reference marker for n lies east of r, the second
  probe goes deeper. The computation continues.
* If it lies west of r, the two probes tie.
* Only if the reference marker is r can the first probe go
  deeper. It must stop exactly one cell beyond r to report.

These [three cases](../../../Rule30/CouplerStripeRiseSeekCut.lean)
also rule out an accidental report after an earlier stop. If
there is no difference, every round continues.

On input 10 the first difference is at the first pin. At its
rank the computed XOR at the neighboring pin is high. Thus the
first probe stops there and the second stops one cell shallower.
On 11 the first probe passes both pins. On 01 the difference
is in a gap. On 00 there is either no difference or the first
one is the guard, also in a gap.

## Scope and replay

The address and arrival time are unbounded across inputs.
For this family the answer is still a function of two prepared
bits. The equivalence gives no simulation of arbitrary programs
and no general halting criterion. A stronger test would be to
read a decision produced by an unbounded computation with this
same observation budget.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_seek
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_seek
```

The default replay checks every input pair at depths 19 and 23
and compares the local verdict with both actual marker depths.
On input 10 the contacts occur at ticks 31,457,289 and
125,829,132 respectively. The numerical replay covers finitely
many rounds. The equivalence for all rounds is a Lean theorem.
