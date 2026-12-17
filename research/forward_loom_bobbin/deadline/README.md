# One cubic deadline tests any number of timers

Install a deadline j and any finite list of nonnegative integers
in the [five-rule Bobbin source](../fifo/README.md).
The raw tape empties **exactly when every integer is at most j**.
The encoding of each integer depends only on that integer. There
is no common cap on the operands and no computation of their
maximum in the input compiler.

The decision sweep depends only on j. Its absolute command time
also depends on how many bits the other timers contain. The input
size and the command cost through the verdict have polynomial
bounds in the timer values.

## Construction

Let C(n,k) be the [cubic clock](../../../Rule30/ForwardLoomBobbinCubicClock.lean)
producing k copies of residue 3 in exactly 2n sweeps. Install the FIFO

    C(j,4) C(i₁,5) C(i₂,5) ... C(iₘ,5)

at write position q = 0. The
[fixed X/Y encoding](../../../Rule30/ForwardLoomBobbinRaceWrite.lean) uses six
records per digit, with four final X records and one extra zero.
The first two sweeps install the indicated FIFO.

Before sweep 2j, each completed data timer sends five copies of 3.
They disappear on the next pass without changing q. On sweep 2j
the four threes in front set q to 4. Data timers due that same
sweep also disappear without affecting q. Every unfinished timer
instead produces a nonempty word without any 3 and leaves q at 4.
At phase 4 this last property is permanent. Thus a single late
timer suffices to prevent exhaustion forever.

The key invariant is stronger than correctness at the time of
release. At every earlier even step, a clock is either an active
box or two active subclocks around a dormant middle. The interior
of a box and the dormant words use only 0, 1, 2. On entry at q = 4
an active box starts with a 3, so the interior is read at q = 0.
Its four final threes restore q = 4. Dormant words are read at
q = 4. Neither case produces a 3. The same induction at q = 0
excludes a 4 from both ordinary sweeps of each pair. Hence there
is no branching of a high before or during the decision sweep.

* [Deadline](../../../Rule30/ForwardLoomBobbinDeadline.lean) proves the
  invariants of the active boxes and the dormant words.
* [Clock](../../../Rule30/ForwardLoomBobbinDeadlineClock.lean) checks every
  intermediate even step of the recursive timers.
* [Compare](../../../Rule30/ForwardLoomBobbinDeadlineCompare.lean) combines
  an arbitrary list and proves the permanent survival criterion.
* [Result](../../../Rule30/ForwardLoomBobbinDeadlineResult.lean) proves the
  exact first empty command and both bounds below.

## Costs and checks

For L FIFO digits the initial binary length is 30L+21, with

    L ≤ 35j³+4 + sum of (35i³+5) over the operands.

Generation 2j+3 of the original binary run contains no more highs
on success. It still has at least four zeros. The beginning of
generation 2j+4 is precisely the first empty command in that case.
This date is at most (75+10j)L+45 on either branch.

For j = 5 and operands 1,5,4 the raw input has 23841 bits. The last
highs are gone at command 66785. The remaining nine zeros drain by
66794. Replacing only the timer 5 by 6 gives 27441 initial bits.
At command 78279 ten high positions remain in the permanent family.

This is a result about the tag system. It does not implement its
unbounded clocks in Rule 30.

    python -m research forward_loom_bobbin_deadline 5 1 5 4
    python -m research forward_loom_bobbin_deadline 5 1 6 4
    python -m unittest discover -s tests -p test_forward_loom_bobbin_deadline.py
    lake build Rule30.ForwardLoomBobbinDeadlineResult
