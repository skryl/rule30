# A uniform cable timed to a generated mark

Both alarms finish on tick **47(q+1)** when q is the zero-based first
marked command of the paired tape below. Neither fires earlier. Without
a mark both stay silent forever.

* Watch sites −6 through 0 for the literal word `1000101`.
* Independently, watch site zero for the eight successive bits
  `00111001` in time order.

These tests run at every tick with no phase, length or enable input.
They agree on the first report. Later behavior is unspecified.
[The Lean theorem](../../../Rule30/ForwardLoomClock.lean) covers all finite
binary messages on the paired input family. The autonomous part after
installation consists solely of Rule 30.

## What the source does

Use the three cyclic appendants `001,010010,∅` of the
[Loom latch](../latch/README.md), marking a one read in slot 2.
Group message bits into pairs ab, padding the last missing b with zero.
Put `a00b10` on the initial tape for each pair.

Neither of the two passes over slot 2 within that block sees a one.
Independently, a and b each cause an append of `001` if set. The
constant one then causes a single append of `010010`. If pair k is
the first with either control set and there are m pairs, the initial
pass costs 6m commands. Each earlier pair has appended six symbols
without any mark among them. The first newly appended `001` marks at

~~~
q = 6(m+k) + 2.
~~~

With all controls clear, every nonempty input instead generates a
permanently silent tape of unbounded length. The empty initial tape
stays empty and does not mark. This test targets the **marked command**,
not queue exhaustion.

## The physical route

Let B(i) be bit (70+i) mod 141, counting from bit zero at the low end of

~~~
1eb160453661dba76491727ff63f00268300
~~~

Start with B everywhere. Its ordinary evolution is B(i−23t).
Use m consecutive blocks of 141 cells from site 141m. For pair k set

~~~
p = 141(m+k) + 71
x(p−3) = NOT a
x(p)   = b
~~~

All other sites retain their original values. A single letter changes
a single site. The encoder uses no inverse solve, first-mark search or
precomputed disjunction.

At tick six the cell p−3 contains **a OR b**. For the first active
pair, the entire region to its west agrees with the moving background.
At tick nine the first departure from that background occurs at p−5.
Neither assertion requires any particular continuation beyond p+1.
A six-tick return then repeats indefinitely, carrying the leading
departure exactly three sites west per return. The recurrence allows
an arbitrary wake. Every intermediate tick still agrees with the
background through the next destination until the arrival itself.

This gives the first arrival at site zero on tick

~~~
9 + 2(p−5) = 282(m+k) + 141 = 47(q+1).
~~~

The leading one finishes both fixed words. Neither word occurs at any
of the 141 phases of the undisturbed line. Lean checks these finite
tables and the local return with kernel reduction, then proves
unbounded travel, source timing and all-time exclusion by induction.

## Scope

The controlled inputs form a decidable subfamily. The pulse is
launched by the initial pair, before that pair's appended symbol is
read by the source. Its arrival is synchronized to the generated
mark. The fixed-rate `Simulation` relation compares the observations
along the two runs. It gives no physical realization of arbitrary
queue updates. All-zero messages of every length even give the same
infinite row. Rejection on the silent branch uses the intact periodic
line. Arbitrary eastern continuations are allowed after an **active**
sender, with no promise of silence on arbitrary perturbations.
A universal marked cyclic tag alarm remains open.

## Reproduce

~~~sh
lake build Rule30.ForwardLoomClock
python3 -m research forward_loom_corridor 00000101
python3 -m research forward_loom_corridor 00000000
python3 -m unittest discover -s tests -p test_forward_loom_corridor.py
~~~

The two examples have equal width 564. The first reports at tick
1833 for source command 38. The second is permanently silent.
The replay checks all station ticks through 2538 independently of
the source and also tests the four internal gate outputs at tick six.
